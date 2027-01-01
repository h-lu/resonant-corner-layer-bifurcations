module
public import Resonant.Rotation.Domain

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def pole (j : ℕ) : E (j+1) := EuclideanSpace.single 0 1

lemma pole_norm (j : ℕ) : ‖pole j‖ = 1 := by simp [pole]

lemma nonempty (hd : Geometry d) (hp : HalfSpace d) (j : ℕ) (r : ℝ) :
    (rotated d j r).surface.Nonempty := by
  obtain ⟨a,ha⟩ := hd.surface_nonempty
  rw [surface hp]
  exact ⟨ray (pole j) a,(show quotient (k+1) j (ray (pole j) a) ∈ d.surface by
    rwa [section_eq (pole_norm j) (hp _ ha.1).le])⟩

lemma lower (hd : Geometry d) (hp : HalfSpace d) (x : E (k+1+j)) (r : ℝ) :
    infDist (quotient (k+1) j x) d.surface ≤ infDist x (rotated d j r).surface := by
  rw [le_infDist (nonempty hd hp j r),surface hp]
  exact fun y hy => (infDist_le_dist_of_mem (show quotient (k+1) j y ∈ d.surface from hy)).trans (contract x y)

lemma nearest (hd : Geometry d) (hp : HalfSpace d)
    (hx : 0 < tau (quotient (k+1) j x)) (ha : a ∈ d.surface)
    (he : dist (quotient (k+1) j x) a = infDist (quotient (k+1) j x) d.surface) (r : ℝ) :
    infDist x (rotated d j r).surface = infDist (quotient (k+1) j x) d.surface := by
  refine le_antisymm ?_ (lower hd hp x r)
  have hm : ray (dir (k := k) (j := j) x) a ∈ (rotated d j r).surface := by
    rw [surface hp,mem_preimage,section_eq (dir_norm hx) (hp _ ha.1).le]
    exact ha
  apply (infDist_le_dist_of_mem hm).trans
  have ht := ray_dist (dir_norm hx) (quotient (k+1) j x) a
  rw [recover hx,he] at ht
  exact ht.le

lemma same_dir (hx : 0 < tau (quotient (k+1) j x)) (hy : 0 < tau (quotient (k+1) j y))
    (he : dist x y = dist (quotient (k+1) j x) (quotient (k+1) j y)) :
    dir (k := k) (j := j) y = dir (k := k) (j := j) x := by
  apply unique (dir_norm hx) (dir_norm hy) hx hy
  rwa [recover hx,recover hy]

lemma equal (hp : HalfSpace d) (hx : 0 < tau (quotient (k+1) j x))
    (hy : quotient (k+1) j y ∈ d.surface)
    (he : dist x y = infDist (quotient (k+1) j x) d.surface)
    (hu : ∀ b ∈ d.surface, dist (quotient (k+1) j x) b =
      infDist (quotient (k+1) j x) d.surface → b = a) :
    y = ray (dir (k := k) (j := j) x) a := by
  have hh := le_antisymm ((contract x y).trans he.le) (infDist_le_dist_of_mem hy)
  have hq := hu _ hy hh
  have hn := hp _ hy.1
  have hl := recover hn
  rw [same_dir hx hn (he.trans hh.symm),hq] at hl
  exact hl.symm

end Corner.Rotation
