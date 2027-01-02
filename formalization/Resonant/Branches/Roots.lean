module
public import Resonant.Branches.Direction
public import Resonant.Branches.Embedding

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma root_x (ht : |t| ≤ h^q) (hy : y^2 = -(localChart B U j h K F W).m t) :
    let x := inverseY B U j h (h^K) t y
    let χ := localChart B U j h K F W
    |x| < h^T ∧ χ.Y t x = y ∧ χ.G t x = 0 := by
  have hs := s.inside ht (s.data.root_inside ht hy).le
  refine ⟨hs.1,hs.2.1,?_⟩
  have he := Germ.Morse.Strip.square (s.data.tests t ht) hs.1.le
  change mass B U j h t * graphG B U j h ((h^K)^4) t (inverseY B U j h (h^K) t y) =
    (localChart B U j h K F W).m t +
      (coord B U j h (h^K) t (inverseY B U j h (h^K) t y))^2 at he
  rw [hs.2.1,hy,add_neg_cancel] at he
  exact (mul_eq_zero.mp he).resolve_left (s.data.rect.spectrum.band.frame t ht).oriented.2.ne'

lemma solves (ht : |t| ≤ h^q) (hy : y^2 = -(localChart B U j h K F W).m t) :
    Solves B.d (timeH h t) ((localChart B U j h K F W).u t y) := by
  have hr := s.root_x ht hy
  have hp := s.data.graph ht hr.1.le
  exact hp.sec.solves hp.good hr.2.2 hp.classical hp.rep

lemma signed (ht : |t| ≤ h^q) (hy : y^2 = -(localChart B U j h K F W).m t) :
    SignedInertia B.d (timeH h t) ((localChart B U j h K F W).u t y) j y :=
  (s.data.eigen ht (s.data.root_inside ht hy).le).2

lemma coord_x (ht : |t| ≤ h^q) (hx : |x| ≤ h^T) :
    let χ := localChart B U j h K F W
    ContDiffAt ℝ ∞ (χ.Y t) x ∧ 0 < deriv (χ.Y t) x := by
  have hg := (s.data.minimum ht).2.1 x hx
  obtain ⟨_,_,_,_,_,_,_,hr,hpos,_⟩ := hg
  exact ⟨hr.comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id),hpos⟩

lemma coord_t (ht : |t| ≤ h^q) (hx : |x| ≤ h^T) :
    ContDiffAt ℝ ∞ (fun z => (localChart B U j h K F W).Y z x) t :=
  ((s.data.reg t ht).coord (s.data.tests t ht) hx).comp (f := fun y => (y,x)) t
    (contDiffAt_id.prodMk contDiffAt_const)

end Local

end Corner.Turning
