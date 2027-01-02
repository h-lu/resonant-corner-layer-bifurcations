module
public import Resonant.WaveDecay.Support

@[expose] public noncomputable section
namespace Corner.WaveDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}

lemma total (hx : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    (∫ p, divergence X p) = 0 := by
  let L (i : Fin n) := (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
  have hi i : Integrable (fun x => fderiv ℝ X x (standard i) i) volume :=
    (L i).integrable_comp (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hx hc (standard i))
  have hz (i : Fin n) : (∫ x, fderiv ℝ X x (standard i) i) = 0 := by
    change (∫ x, L i (fderiv ℝ X x (standard i))) = 0
    rw [(L i).integral_comp_comm
        (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hx hc (standard i)),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hx hc,map_zero]
  unfold divergence
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hz]

def angle (F : Phase A) (u : E n × E n) (h θ : ℝ) (p : E n) :=
  ⟪u.1-u.2,F.mixed (u,p)⟫ / h + θ

lemma angle_reg (F : Phase A) (u : E n × E n) (h θ : ℝ) :
    ContDiff ℝ ∞ (angle F u h θ) :=
  ((contDiff_const.inner ℝ (F.mixed_reg.comp
    ((contDiff_const (c := u)).prodMk contDiff_id))).div_const h).add contDiff_const

lemma angle_deriv (hg : F.Good a.1) (h θ : ℝ) (p : E n) :
    fderiv ℝ (angle F a.1 h θ) p (speed F a p) = ⟪a.1.1-a.1.2,a.2⟫/h := by
  let L := InnerProductSpace.toDual ℝ (E n) (a.1.1-a.1.2)
  have hd := ((h⁻¹ • L).hasFDerivAt.comp p (F.diff a.1 p)).add_const θ
  have hi : F.jacobian (a.1,p) (speed F a p) = a.2 :=
    ((hg p).2.1.inverse_apply_eq.mp rfl).symm
  unfold angle
  simp_rw [div_eq_inv_mul]
  erw [hd.fderiv]
  change h⁻¹ • L (F.jacobian (a.1,p) (speed F a p)) = _
  rw [hi,smul_eq_mul]
  rfl

def wave (F : Phase A) (a : Param n) (k : ℕ) (h θ : ℝ) (p : E n) :=
  result F k (a,p) * Real.cos (angle F a.1 h θ p)

lemma wave_int (hg : Good F a.1) (k : ℕ) (h θ : ℝ) :
    Integrable (wave F a k h θ) volume :=
  ((slice hg k).continuous.mul (Real.continuous_cos.comp (angle_reg F a.1 h θ).continuous)).integrable_of_hasCompactSupport
    ((compact F a k).mul_right)

end Corner.WaveDecay
