"""Small blocking OpenCL 1.2 driver. No packages outside the standard library."""

import ctypes as ct
import os

api = ct.WinDLL("OpenCL.dll") if os.name == "nt" else ct.CDLL("libOpenCL.so.1")
ptr, ui, sz, flag, err_t = ct.c_void_p, ct.c_uint, ct.c_size_t, ct.c_ulonglong, ct.c_int


def error(code, label):
    if code != 0:
        raise RuntimeError(f"OpenCL {label} returned {code}")


def checked(f, *args):
    error(f(*args), f.__name__)


def create(f, *args):
    e = err_t()
    f.restype = ptr
    v = f(*args, ct.byref(e))
    error(e.value, f.__name__)
    if not v:
        raise RuntimeError(f"{f.__name__} returned a null handle")
    return ptr(v)


def devices():
    m = ui()
    checked(api.clGetPlatformIDs, 0, None, ct.byref(m))
    p = (ptr*m.value)()
    checked(api.clGetPlatformIDs, m, p, None)
    for platform in p:
        status = api.clGetDeviceIDs(ptr(platform), flag(4), 0, None, ct.byref(m))
        if status == -1:
            continue
        error(status, "clGetDeviceIDs")
        a = (ptr*m.value)()
        checked(api.clGetDeviceIDs, ptr(platform), flag(4), m, a, None)
        for v in a:
            b = ct.create_string_buffer(1024)
            checked(api.clGetDeviceInfo,ptr(v),0x102b,sz(len(b)),b,None)
            yield ptr(v), b.value.decode("utf8")


def view(buf):
    v = memoryview(buf).cast("B")
    if v.readonly or not v.contiguous:
        raise ValueError("A writable contiguous buffer is required")
    return (ct.c_ubyte*len(v)).from_buffer(v)


class Device:
    def __init__(self, name):
        self.handles=[]
        self.device, self.name = next((d,s) for d,s in devices() if name in s)
        self.array = (ptr*1)(self.device)
        self.context = self.new("Context", None,1,self.array,None,None)
        self.queue = self.new("CommandQueue", self.context,self.device,flag(0))
        self.sizes = {}

    def new(self, what, *args):
        handle = create(getattr(api,"clCreate"+what),*args)
        release = "MemObject" if what=="Buffer" else what.split("WithSource")[0]
        self.handles.append((getattr(api,"clRelease"+release),handle))
        return handle

    def buffer(self, data):
        if isinstance(data, int):
            mem=self.new("Buffer",self.context,flag(1),sz(data),None)
            length=data
        else:
            b=view(data)
            length=len(b)
            mem=self.new("Buffer",self.context,flag(4 | 32), sz(length), b)
        self.sizes[mem.value] = length
        return mem

    def kernel(self, code, name):
        s=code.encode("ascii")
        prog=self.new("ProgramWithSource",self.context,1,
                      (ct.c_char_p*1)(s),(sz*1)(len(s)))
        status=api.clBuildProgram(prog,1,self.array,b"-cl-std=CL1.2",None,None)
        if status:
            log=ct.create_string_buffer(16384)
            api.clGetProgramBuildInfo(prog,self.device,0x1183,sz(len(log)),log,None)
            raise RuntimeError(log.value.decode("utf8","replace"))
        return self.new("Kernel",prog,name.encode("ascii"))

    def run(self, kernel, args, dims, local):
        for i,arg in enumerate(args):
            obj=arg if isinstance(arg,ptr) else ui(arg)
            checked(api.clSetKernelArg,kernel,i,sz(ct.sizeof(obj)),ct.byref(obj))
        checked(api.clEnqueueNDRangeKernel,self.queue,kernel,len(dims),None,
                (sz*len(dims))(*dims),(sz*len(dims))(*local),0,None,None)
        checked(api.clFinish,self.queue)

    def access(self, mem, buf, write=False):
        b=view(buf)
        if len(b) > self.sizes[mem.value]:
            raise ValueError("OpenCL buffer size")
        op = api.clEnqueueWriteBuffer if write else api.clEnqueueReadBuffer
        checked(op,self.queue,mem,1,sz(0),sz(len(b)),b,0,None,None)

    def close(self):
        while self.handles:
            op,obj = self.handles.pop()
            checked(op,obj)

    def __enter__(self):
        return self

    def __exit__(self,*exc):
        self.close()
