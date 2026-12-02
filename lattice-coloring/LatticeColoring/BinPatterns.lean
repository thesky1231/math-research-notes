import LatticeColoring.BinFrame

namespace HamiltonBins

/-! Each pattern below supplies five small points. Its six implications rule out
both possible colors of the radial edge to the starting point. -/

private theorem pattern1 {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f)
    (a0 : 4*x-6*y-13 > 0)
    (a1 : y-3 ≠ 0)
    (a2 : y ≠ 0)
    (a3 : x-2*y-1 ≠ 0)
    : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  have p0d : (2:ℤ)^2+((-3):ℤ)^2 < 2*(x*2+y*(-3)) := by ring_nf; omega
  have p0c : x*(-3) ≠ y*2 := by clear p0d; intro z; ring_nf at z; omega
  have p1d : (2:ℤ)^2+(3:ℤ)^2 < 2*(x*2+y*3) := by clear p0d p0c; ring_nf; omega
  have p1c : x*3 ≠ y*2 := by clear p0d p0c p1d; intro z; ring_nf at z; omega
  have p2d : (4:ℤ)^2+((-3):ℤ)^2 < 2*(x*4+y*(-3)) := by clear p0d p0c p1d p1c; ring_nf; omega
  have p2c : x*(-3) ≠ y*4 := by clear p0d p0c p1d p1c p2d; intro z; ring_nf at z; omega
  have p3d : (4:ℤ)^2+((-1):ℤ)^2 < 2*(x*4+y*(-1)) := by clear p0d p0c p1d p1c p2d p2c; ring_nf; omega
  have p3c : x*(-1) ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d; intro z; ring_nf at z; omega
  have p4d : (4:ℤ)^2+(3:ℤ)^2 < 2*(x*4+y*3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c; ring_nf; omega
  have p4c : x*3 ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d; intro z; ring_nf at z; omega
  have e0n : (x-2)^2+(y-3)^2 ≠ (x-2)^2+(y-(-3))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c; intro z; ring_nf at z; omega
  have e0c : (x-2)*(y-(-3)) ≠ (y-3)*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n; intro z; ring_nf at z; omega
  have e1n : (x-2)^2+(y-(-3))^2 ≠ (x-4)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c; intro z; ring_nf at z; omega
  have e1c : (x-2)*(y-3) ≠ (y-(-3))*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n; intro z; ring_nf at z; omega
  have e2n : (x-4)^2+(y-3)^2 ≠ (x-2)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c; intro z; ring_nf at z; omega
  have e2c : (x-4)*(y-3) ≠ (y-3)*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n; intro z; ring_nf at z; omega
  have e3n : (x-2)^2+(y-3)^2 ≠ (x-4)^2+(y-(-1))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c; intro z; ring_nf at z; omega
  have e3c : (x-2)*(y-(-1)) ≠ (y-3)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n; intro z; ring_nf at z; omega
  have e4n : (x-4)^2+(y-(-1))^2 ≠ (x-4)^2+(y-(-3))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c; intro z; ring_nf at z; omega
  have e4c : (x-4)*(y-(-3)) ≠ (y-(-1))*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n; intro z; ring_nf at z; omega
  have e5n : (x-4)^2+(y-(-3))^2 ≠ (x-2)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c; intro z; ring_nf at z; omega
  have e5c : (x-4)*(y-3) ≠ (y-(-3))*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c e5n; intro z; ring_nf at z; omega
  have l0 := radial_label H 2 (-3) (D.three _ (by decide)) (by decide) (by decide) (by decide) p0d p0c
  have l1 := radial_label H 2 3 (D.three _ (by decide)) (by decide) (by decide) (by decide) p1d p1c
  have l2 := radial_label H 4 (-3) (D.three _ (by decide)) (by decide) (by decide) (by decide) p2d p2c
  have l3 := radial_label H 4 (-1) (D.three _ (by decide)) (by decide) (by decide) (by decide) p3d p3c
  have l4 := radial_label H 4 3 (D.three _ (by decide)) (by decide) (by decide) (by decide) p4d p4c
  have e0 := radial_conflict H 2 3 2 (-3) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e0n e0c
  have e1 := radial_conflict H 2 (-3) 4 3 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e1n e1c
  have e2 := radial_conflict H 4 3 2 3 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e2n e2c
  have e3 := radial_conflict H 2 3 4 (-1) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e3n e3c
  have e4 := radial_conflict H 4 (-1) 4 (-3) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e4n e4c
  have e5 := radial_conflict H 4 (-3) 2 3 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e5n e5c
  rcases l1 with start | start
  · have next0 := l0.resolve_left (fun same => e0 ⟨start,same⟩)
    have next1 := l4.resolve_right (fun same => e1 ⟨next0,same⟩)
    exact e2 ⟨next1,start⟩
  · have next0 := l3.resolve_right (fun same => e3 ⟨start,same⟩)
    have next1 := l2.resolve_left (fun same => e4 ⟨next0,same⟩)
    exact e5 ⟨next1,start⟩

private theorem pattern2 {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f)
    (a0 : 4*x-6*y-13 > 0)
    (a1 : x-4*y ≠ 0)
    : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  have p0d : (1:ℤ)^2+(4:ℤ)^2 < 2*(x*1+y*4) := by ring_nf; omega
  have p0c : x*4 ≠ y*1 := by clear p0d; intro z; ring_nf at z; omega
  have p1d : (2:ℤ)^2+((-3):ℤ)^2 < 2*(x*2+y*(-3)) := by clear p0d p0c; ring_nf; omega
  have p1c : x*(-3) ≠ y*2 := by clear p0d p0c p1d; intro z; ring_nf at z; omega
  have p2d : (3:ℤ)^2+((-2):ℤ)^2 < 2*(x*3+y*(-2)) := by clear p0d p0c p1d p1c; ring_nf; omega
  have p2c : x*(-2) ≠ y*3 := by clear p0d p0c p1d p1c p2d; intro z; ring_nf at z; omega
  have p3d : (4:ℤ)^2+(1:ℤ)^2 < 2*(x*4+y*1) := by clear p0d p0c p1d p1c p2d p2c; ring_nf; omega
  have p3c : x*1 ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d; intro z; ring_nf at z; omega
  have p4d : (5:ℤ)^2+((-2):ℤ)^2 < 2*(x*5+y*(-2)) := by clear p0d p0c p1d p1c p2d p2c p3d p3c; ring_nf; omega
  have p4c : x*(-2) ≠ y*5 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d; intro z; ring_nf at z; omega
  have e0n : (x-3)^2+(y-(-2))^2 ≠ (x-2)^2+(y-(-3))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c; intro z; ring_nf at z; omega
  have e0c : (x-3)*(y-(-3)) ≠ (y-(-2))*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n; intro z; ring_nf at z; omega
  have e1n : (x-2)^2+(y-(-3))^2 ≠ (x-5)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c; intro z; ring_nf at z; omega
  have e1c : (x-2)*(y-(-2)) ≠ (y-(-3))*(x-5) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n; intro z; ring_nf at z; omega
  have e2n : (x-5)^2+(y-(-2))^2 ≠ (x-3)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c; intro z; ring_nf at z; omega
  have e2c : (x-5)*(y-(-2)) ≠ (y-(-2))*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n; intro z; ring_nf at z; omega
  have e3n : (x-3)^2+(y-(-2))^2 ≠ (x-1)^2+(y-4)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c; intro z; ring_nf at z; omega
  have e3c : (x-3)*(y-4) ≠ (y-(-2))*(x-1) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n; intro z; ring_nf at z; omega
  have e4n : (x-1)^2+(y-4)^2 ≠ (x-4)^2+(y-1)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c; intro z; ring_nf at z; omega
  have e4c : (x-1)*(y-1) ≠ (y-4)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n; intro z; ring_nf at z; omega
  have e5n : (x-4)^2+(y-1)^2 ≠ (x-3)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c; intro z; ring_nf at z; omega
  have e5c : (x-4)*(y-(-2)) ≠ (y-1)*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c e5n; intro z; ring_nf at z; omega
  have l0 := radial_label H 1 4 (D.three _ (by decide)) (by decide) (by decide) (by decide) p0d p0c
  have l1 := radial_label H 2 (-3) (D.three _ (by decide)) (by decide) (by decide) (by decide) p1d p1c
  have l2 := radial_label H 3 (-2) (D.three _ (by decide)) (by decide) (by decide) (by decide) p2d p2c
  have l3 := radial_label H 4 1 (D.three _ (by decide)) (by decide) (by decide) (by decide) p3d p3c
  have l4 := radial_label H 5 (-2) (D.three _ (by decide)) (by decide) (by decide) (by decide) p4d p4c
  have e0 := radial_conflict H 3 (-2) 2 (-3) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e0n e0c
  have e1 := radial_conflict H 2 (-3) 5 (-2) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e1n e1c
  have e2 := radial_conflict H 5 (-2) 3 (-2) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e2n e2c
  have e3 := radial_conflict H 3 (-2) 1 4 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e3n e3c
  have e4 := radial_conflict H 1 4 4 1 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e4n e4c
  have e5 := radial_conflict H 4 1 3 (-2) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e5n e5c
  rcases l2 with start | start
  · have next0 := l1.resolve_left (fun same => e0 ⟨start,same⟩)
    have next1 := l4.resolve_right (fun same => e1 ⟨next0,same⟩)
    exact e2 ⟨next1,start⟩
  · have next0 := l0.resolve_right (fun same => e3 ⟨start,same⟩)
    have next1 := l3.resolve_left (fun same => e4 ⟨next0,same⟩)
    exact e5 ⟨next1,start⟩

private theorem pattern3 {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f)
    (a0 : y ≠ 0)
    (a1 : x-4*y ≠ 0)
    (a2 : x-3*y-2 ≠ 0)
    (a3 : x-y ≠ 0)
    (a4 : 2*x-3*y ≠ 0)
    : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  have p0d : (1:ℤ)^2+(4:ℤ)^2 < 2*(x*1+y*4) := by ring_nf; omega
  have p0c : x*4 ≠ y*1 := by clear p0d; intro z; ring_nf at z; omega
  have p1d : (3:ℤ)^2+((-2):ℤ)^2 < 2*(x*3+y*(-2)) := by clear p0d p0c; ring_nf; omega
  have p1c : x*(-2) ≠ y*3 := by clear p0d p0c p1d; intro z; ring_nf at z; omega
  have p2d : (3:ℤ)^2+(2:ℤ)^2 < 2*(x*3+y*2) := by clear p0d p0c p1d p1c; ring_nf; omega
  have p2c : x*2 ≠ y*3 := by clear p0d p0c p1d p1c p2d; intro z; ring_nf at z; omega
  have p3d : (4:ℤ)^2+((-1):ℤ)^2 < 2*(x*4+y*(-1)) := by clear p0d p0c p1d p1c p2d p2c; ring_nf; omega
  have p3c : x*(-1) ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d; intro z; ring_nf at z; omega
  have p4d : (4:ℤ)^2+(1:ℤ)^2 < 2*(x*4+y*1) := by clear p0d p0c p1d p1c p2d p2c p3d p3c; ring_nf; omega
  have p4c : x*1 ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d; intro z; ring_nf at z; omega
  have e0n : (x-3)^2+(y-(-2))^2 ≠ (x-3)^2+(y-2)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c; intro z; ring_nf at z; omega
  have e0c : (x-3)*(y-2) ≠ (y-(-2))*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n; intro z; ring_nf at z; omega
  have e1n : (x-3)^2+(y-2)^2 ≠ (x-4)^2+(y-(-1))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c; intro z; ring_nf at z; omega
  have e1c : (x-3)*(y-(-1)) ≠ (y-2)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n; intro z; ring_nf at z; omega
  have e2n : (x-4)^2+(y-(-1))^2 ≠ (x-3)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c; intro z; ring_nf at z; omega
  have e2c : (x-4)*(y-(-2)) ≠ (y-(-1))*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n; intro z; ring_nf at z; omega
  have e3n : (x-3)^2+(y-(-2))^2 ≠ (x-1)^2+(y-4)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c; intro z; ring_nf at z; omega
  have e3c : (x-3)*(y-4) ≠ (y-(-2))*(x-1) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n; intro z; ring_nf at z; omega
  have e4n : (x-1)^2+(y-4)^2 ≠ (x-4)^2+(y-1)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c; intro z; ring_nf at z; omega
  have e4c : (x-1)*(y-1) ≠ (y-4)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n; intro z; ring_nf at z; omega
  have e5n : (x-4)^2+(y-1)^2 ≠ (x-3)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c; intro z; ring_nf at z; omega
  have e5c : (x-4)*(y-(-2)) ≠ (y-1)*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c e5n; intro z; ring_nf at z; omega
  have l0 := radial_label H 1 4 (D.three _ (by decide)) (by decide) (by decide) (by decide) p0d p0c
  have l1 := radial_label H 3 (-2) (D.three _ (by decide)) (by decide) (by decide) (by decide) p1d p1c
  have l2 := radial_label H 3 2 (D.three _ (by decide)) (by decide) (by decide) (by decide) p2d p2c
  have l3 := radial_label H 4 (-1) (D.three _ (by decide)) (by decide) (by decide) (by decide) p3d p3c
  have l4 := radial_label H 4 1 (D.three _ (by decide)) (by decide) (by decide) (by decide) p4d p4c
  have e0 := radial_conflict H 3 (-2) 3 2 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e0n e0c
  have e1 := radial_conflict H 3 2 4 (-1) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e1n e1c
  have e2 := radial_conflict H 4 (-1) 3 (-2) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e2n e2c
  have e3 := radial_conflict H 3 (-2) 1 4 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e3n e3c
  have e4 := radial_conflict H 1 4 4 1 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e4n e4c
  have e5 := radial_conflict H 4 1 3 (-2) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e5n e5c
  rcases l1 with start | start
  · have next0 := l2.resolve_left (fun same => e0 ⟨start,same⟩)
    have next1 := l3.resolve_right (fun same => e1 ⟨next0,same⟩)
    exact e2 ⟨next1,start⟩
  · have next0 := l0.resolve_right (fun same => e3 ⟨start,same⟩)
    have next1 := l4.resolve_left (fun same => e4 ⟨next0,same⟩)
    exact e5 ⟨next1,start⟩

private theorem pattern4 {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f)
    (a0 : y ≠ 0)
    (a1 : x-3*y-2 ≠ 0)
    (a2 : x-2*y-4 ≠ 0)
    (a3 : x-y-6 ≠ 0)
    (a4 : 2*x-3*y ≠ 0)
    : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  have p0d : (1:ℤ)^2+(4:ℤ)^2 < 2*(x*1+y*4) := by ring_nf; omega
  have p0c : x*4 ≠ y*1 := by clear p0d; intro z; ring_nf at z; omega
  have p1d : (3:ℤ)^2+((-2):ℤ)^2 < 2*(x*3+y*(-2)) := by clear p0d p0c; ring_nf; omega
  have p1c : x*(-2) ≠ y*3 := by clear p0d p0c p1d; intro z; ring_nf at z; omega
  have p2d : (3:ℤ)^2+(2:ℤ)^2 < 2*(x*3+y*2) := by clear p0d p0c p1d p1c; ring_nf; omega
  have p2c : x*2 ≠ y*3 := by clear p0d p0c p1d p1c p2d; intro z; ring_nf at z; omega
  have p3d : (4:ℤ)^2+((-1):ℤ)^2 < 2*(x*4+y*(-1)) := by clear p0d p0c p1d p1c p2d p2c; ring_nf; omega
  have p3c : x*(-1) ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d; intro z; ring_nf at z; omega
  have p4d : (5:ℤ)^2+((-2):ℤ)^2 < 2*(x*5+y*(-2)) := by clear p0d p0c p1d p1c p2d p2c p3d p3c; ring_nf; omega
  have p4c : x*(-2) ≠ y*5 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d; intro z; ring_nf at z; omega
  have e0n : (x-3)^2+(y-2)^2 ≠ (x-3)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c; intro z; ring_nf at z; omega
  have e0c : (x-3)*(y-(-2)) ≠ (y-2)*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n; intro z; ring_nf at z; omega
  have e1n : (x-3)^2+(y-(-2))^2 ≠ (x-1)^2+(y-4)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c; intro z; ring_nf at z; omega
  have e1c : (x-3)*(y-4) ≠ (y-(-2))*(x-1) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n; intro z; ring_nf at z; omega
  have e2n : (x-1)^2+(y-4)^2 ≠ (x-3)^2+(y-2)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c; intro z; ring_nf at z; omega
  have e2c : (x-1)*(y-2) ≠ (y-4)*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n; intro z; ring_nf at z; omega
  have e3n : (x-3)^2+(y-2)^2 ≠ (x-4)^2+(y-(-1))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c; intro z; ring_nf at z; omega
  have e3c : (x-3)*(y-(-1)) ≠ (y-2)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n; intro z; ring_nf at z; omega
  have e4n : (x-4)^2+(y-(-1))^2 ≠ (x-5)^2+(y-(-2))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c; intro z; ring_nf at z; omega
  have e4c : (x-4)*(y-(-2)) ≠ (y-(-1))*(x-5) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n; intro z; ring_nf at z; omega
  have e5n : (x-5)^2+(y-(-2))^2 ≠ (x-3)^2+(y-2)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c; intro z; ring_nf at z; omega
  have e5c : (x-5)*(y-2) ≠ (y-(-2))*(x-3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c e5n; intro z; ring_nf at z; omega
  have l0 := radial_label H 1 4 (D.three _ (by decide)) (by decide) (by decide) (by decide) p0d p0c
  have l1 := radial_label H 3 (-2) (D.three _ (by decide)) (by decide) (by decide) (by decide) p1d p1c
  have l2 := radial_label H 3 2 (D.three _ (by decide)) (by decide) (by decide) (by decide) p2d p2c
  have l3 := radial_label H 4 (-1) (D.three _ (by decide)) (by decide) (by decide) (by decide) p3d p3c
  have l4 := radial_label H 5 (-2) (D.three _ (by decide)) (by decide) (by decide) (by decide) p4d p4c
  have e0 := radial_conflict H 3 2 3 (-2) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e0n e0c
  have e1 := radial_conflict H 3 (-2) 1 4 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e1n e1c
  have e2 := radial_conflict H 1 4 3 2 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e2n e2c
  have e3 := radial_conflict H 3 2 4 (-1) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e3n e3c
  have e4 := radial_conflict H 4 (-1) 5 (-2) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e4n e4c
  have e5 := radial_conflict H 5 (-2) 3 2 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e5n e5c
  rcases l2 with start | start
  · have next0 := l1.resolve_left (fun same => e0 ⟨start,same⟩)
    have next1 := l0.resolve_right (fun same => e1 ⟨next0,same⟩)
    exact e2 ⟨next1,start⟩
  · have next0 := l3.resolve_right (fun same => e3 ⟨start,same⟩)
    have next1 := l4.resolve_left (fun same => e4 ⟨next0,same⟩)
    exact e5 ⟨next1,start⟩

private theorem pattern5 {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f)
    (a0 : 8*x-6*y-25 > 0)
    (a1 : y-3 ≠ 0)
    (a2 : x-2*y-1 ≠ 0)
    (a3 : 3*x-4*y ≠ 0)
    : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  have p0d : (1:ℤ)^2+(4:ℤ)^2 < 2*(x*1+y*4) := by ring_nf; omega
  have p0c : x*4 ≠ y*1 := by clear p0d; intro z; ring_nf at z; omega
  have p1d : (2:ℤ)^2+(3:ℤ)^2 < 2*(x*2+y*3) := by clear p0d p0c; ring_nf; omega
  have p1c : x*3 ≠ y*2 := by clear p0d p0c p1d; intro z; ring_nf at z; omega
  have p2d : (4:ℤ)^2+((-3):ℤ)^2 < 2*(x*4+y*(-3)) := by clear p0d p0c p1d p1c; ring_nf; omega
  have p2c : x*(-3) ≠ y*4 := by clear p0d p0c p1d p1c p2d; intro z; ring_nf at z; omega
  have p3d : (4:ℤ)^2+((-1):ℤ)^2 < 2*(x*4+y*(-1)) := by clear p0d p0c p1d p1c p2d p2c; ring_nf; omega
  have p3c : x*(-1) ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d; intro z; ring_nf at z; omega
  have p4d : (4:ℤ)^2+(3:ℤ)^2 < 2*(x*4+y*3) := by clear p0d p0c p1d p1c p2d p2c p3d p3c; ring_nf; omega
  have p4c : x*3 ≠ y*4 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d; intro z; ring_nf at z; omega
  have e0n : (x-2)^2+(y-3)^2 ≠ (x-1)^2+(y-4)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c; intro z; ring_nf at z; omega
  have e0c : (x-2)*(y-4) ≠ (y-3)*(x-1) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n; intro z; ring_nf at z; omega
  have e1n : (x-1)^2+(y-4)^2 ≠ (x-4)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c; intro z; ring_nf at z; omega
  have e1c : (x-1)*(y-3) ≠ (y-4)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n; intro z; ring_nf at z; omega
  have e2n : (x-4)^2+(y-3)^2 ≠ (x-2)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c; intro z; ring_nf at z; omega
  have e2c : (x-4)*(y-3) ≠ (y-3)*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n; intro z; ring_nf at z; omega
  have e3n : (x-2)^2+(y-3)^2 ≠ (x-4)^2+(y-(-1))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c; intro z; ring_nf at z; omega
  have e3c : (x-2)*(y-(-1)) ≠ (y-3)*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n; intro z; ring_nf at z; omega
  have e4n : (x-4)^2+(y-(-1))^2 ≠ (x-4)^2+(y-(-3))^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c; intro z; ring_nf at z; omega
  have e4c : (x-4)*(y-(-3)) ≠ (y-(-1))*(x-4) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n; intro z; ring_nf at z; omega
  have e5n : (x-4)^2+(y-(-3))^2 ≠ (x-2)^2+(y-3)^2 := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c; intro z; ring_nf at z; omega
  have e5c : (x-4)*(y-3) ≠ (y-(-3))*(x-2) := by clear p0d p0c p1d p1c p2d p2c p3d p3c p4d p4c e0n e0c e1n e1c e2n e2c e3n e3c e4n e4c e5n; intro z; ring_nf at z; omega
  have l0 := radial_label H 1 4 (D.three _ (by decide)) (by decide) (by decide) (by decide) p0d p0c
  have l1 := radial_label H 2 3 (D.three _ (by decide)) (by decide) (by decide) (by decide) p1d p1c
  have l2 := radial_label H 4 (-3) (D.three _ (by decide)) (by decide) (by decide) (by decide) p2d p2c
  have l3 := radial_label H 4 (-1) (D.three _ (by decide)) (by decide) (by decide) (by decide) p3d p3c
  have l4 := radial_label H 4 3 (D.three _ (by decide)) (by decide) (by decide) (by decide) p4d p4c
  have e0 := radial_conflict H 2 3 1 4 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e0n e0c
  have e1 := radial_conflict H 1 4 4 3 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e1n e1c
  have e2 := radial_conflict H 4 3 2 3 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e2n e2c
  have e3 := radial_conflict H 2 3 4 (-1) 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e3n e3c
  have e4 := radial_conflict H 4 (-1) 4 (-3) 1 (by decide)
    (D.one _ (by decide)) (by decide) (by decide) (by decide) (by decide) e4n e4c
  have e5 := radial_conflict H 4 (-3) 2 3 2 (by decide)
    (D.two _ (by decide)) (by decide) (by decide) (by decide) (by decide) e5n e5c
  rcases l1 with start | start
  · have next0 := l0.resolve_left (fun same => e0 ⟨start,same⟩)
    have next1 := l4.resolve_right (fun same => e1 ⟨next0,same⟩)
    exact e2 ⟨next1,start⟩
  · have next0 := l3.resolve_right (fun same => e3 ⟨start,same⟩)
    have next1 := l2.resolve_left (fun same => e4 ⟨next0,same⟩)
    exact e5 ⟨next1,start⟩

/-- None of the positive, even counterexamples can have a coordinate exceeding ten. -/
theorem exclude_frame {f : ℕ → ℕ} {x y : ℤ} (H : Frame f x y) (D : Seeds f) : False := by
  have hx := H.lo
  have hy := H.ypos
  have xy := H.slope
  have pxy := H.parity
  by_cases low : 4*x-6*y-13 > 0
  · by_cases ray : x=4*y
    · apply pattern1 H D <;> omega
    · apply pattern2 H D <;> omega
  · by_cases ray : 2*x=3*y
    · apply pattern5 H D <;> omega
    · by_cases diagonal : x=y
      · apply pattern4 H D <;> omega
      · apply pattern3 H D <;> omega

end HamiltonBins
