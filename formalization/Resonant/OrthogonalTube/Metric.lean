module
public import Resonant.OrthogonalTube.Directional

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


def vol (τ : Bool) (A B : Slot → ℝ) (p : Slot) :=
  A p * (if τ then B p else 1)

def co (τ : Bool) (A B : Slot → ℝ) (p : Slot) :=
  vol τ A B p / (A p)^2

structure Metric (τ : Bool) (A B : Slot → ℝ) (X : Slot → E N) (p : Slot) : Prop where
  smooth : ContDiffAt ℝ ∞ X p
  first : DifferentiableAt ℝ A p
  second : DifferentiableAt ℝ B p
  pa : D P A p = 0
  pb : D P B p = 0
  frame : ∀ᶠ q in 𝓝 p, Ortho τ (A q) (B q) (D R X q) (D T X q) (D P X q)

namespace Metric
variable (m : Metric τ A B X p)
include m

lemma atPoint : Ortho τ (A p) (B p) (D R X p) (D T X p) (D P X p) :=
  m.frame.self_of_nhds

lemma dv : DifferentiableAt ℝ (vol τ A B) p := by
  unfold vol
  split_ifs
  · exact m.first.mul m.second
  · exact m.first.mul_const _

lemma dc : DifferentiableAt ℝ (co τ A B) p :=
  by
    have ha := m.atPoint.gp
    unfold co
    simp only [div_eq_mul_inv]
    exact m.dv.mul ((m.first.pow 2).inv (by simpa using ha.ne'))

lemma vol_pos : 0 < vol τ A B p :=
  mul_pos m.atPoint.gp (by split; exact m.atPoint.bp; exact one_pos)

lemma vol_diff (d) : D d (vol τ A B) p =
    D d A p * (if τ then B p else 1) + A p * (if τ then D d B p else 0) := by
  cases τ
  · unfold vol; simp
  · exact D_mul m.first m.second d

lemma co_diff (d) : D d (co τ A B) p * (A p)^2 +
    co τ A B p * (2 * A p * D d A p) = D d (vol τ A B) p := by
  have he : (fun q => co τ A B q * (A q * A q)) =ᶠ[𝓝 p] vol τ A B := by
    filter_upwards [m.frame] with q hq
    exact (show co τ A B q * (A q * A q) = vol τ A B q by
      rw [← sq,co,div_mul_cancel₀ _ (pow_ne_zero _ hq.gp.ne')])
  have hh := D_congr he d
  rw [D_mul (B := fun q => A q * A q) m.dc (m.first.mul m.first),D_mul m.first m.first] at hh
  rw [← hh]
  ring

lemma lenR (d) : D d (fun q => ⟪D R X q,D R X q⟫) p = 0 :=
  (D_congr (G := fun _ => 1) (m.frame.mono fun _ h => h.vv) d).trans (D_const ..)

lemma lenT (d) : D d (fun q => ⟪D T X q,D T X q⟫) p = 2 * A p * D d A p := by
  rw [D_congr (G := fun q => A q * A q) (m.frame.mono fun _ h => h.ww.trans (sq _)) d,
    D_mul m.first m.first]
  ring

lemma lenP (d) : D d (fun q => ⟪D P X q,D P X q⟫) p =
    if τ then 2 * B p * D d B p else 0 := by
  cases τ
  · exact (D_congr (G := fun _ => 0) (m.frame.mono fun _ h => h.uu) d).trans (D_const ..)
  · rw [D_congr (G := fun q => B q * B q)
      (m.frame.mono fun _ h => h.uu.trans (sq _)) d, D_mul m.second m.second]
    simp only [ite_true]
    ring
end Metric


end Corner.OrthogonalTube
