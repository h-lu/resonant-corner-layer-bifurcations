module
public import Resonant.OrthogonalTube.Metric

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


/-- First-order terms in the divergence of the three weighted coordinate columns. -/
def bend (τ : Bool) (A B : Slot → ℝ) (X : Slot → E N) (p : Slot) :=
  D R (vol τ A B) p • D R X p + vol τ A B p • D R (D R X) p +
  (D T (co τ A B) p • D T X p + co τ A B p • D T (D T X) p) +
  (vol τ A B p / (B p)^2) • D P (D P X) p

namespace Metric
variable (m : Metric τ A B X p)
include m

lemma balance (d) : D d (vol τ A B) p =
    co τ A B p * (A p * D d A p) + vol τ A B p / (B p)^2 *
      ((if τ then 2 * B p * D d B p else 0) / 2) := by
  rw [m.vol_diff]
  have ha := m.atPoint.gp
  have hb := m.atPoint.bp
  cases τ <;> simp [co,vol] <;> field_simp

lemma bendR : ⟪bend τ A B X p,D R X p⟫ = 0 := by
  have ht := cross (d := T) (e := R) m.smooth
    (m.frame.mono fun _ h => (real_inner_comm ..).trans h.vw)
  have hp := cross (d := P) (e := R) m.smooth
    (m.frame.mono fun _ h => (real_inner_comm ..).trans h.vu)
  have hw : ⟪D T X p,D R X p⟫ = 0 := (real_inner_comm ..).trans m.atPoint.vw
  simp only [bend,inner_add_left,real_inner_smul_left,m.atPoint.vv,hw,along m.smooth R,
    ht,hp,m.lenR,m.lenT,m.lenP,m.balance]
  ring

lemma bendT : ⟪bend τ A B X p,D T X p⟫ = 0 := by
  have hr := cross (d := R) (e := T) m.smooth (m.frame.mono fun _ h => h.vw)
  have hp := cross (d := P) (e := T) m.smooth
    (m.frame.mono fun _ h => (real_inner_comm ..).trans h.wu)
  have hk := eq_sub_of_add_eq (m.co_diff T)
  simp only [bend,inner_add_left,real_inner_smul_left,m.atPoint.ww,m.atPoint.vw,
    along m.smooth T,hr,hp,m.lenR,m.lenT,m.lenP,hk,m.balance]
  ring

lemma bendP : ⟪bend τ A B X p,D P X p⟫ = 0 := by
  have hr := cross (d := R) (e := P) m.smooth (m.frame.mono fun _ h => h.vu)
  have ht := cross (d := T) (e := P) m.smooth (m.frame.mono fun _ h => h.wu)
  simp only [bend,inner_add_left,real_inner_smul_left,m.atPoint.vu,m.atPoint.wu,
    along m.smooth P,hr,ht,m.lenR,m.lenT,m.lenP,m.pa,m.pb]
  simp

theorem cancel : bend τ A B X p = 0 := m.atPoint.detect m.bendR m.bendT m.bendP
end Metric


end Corner.OrthogonalTube
