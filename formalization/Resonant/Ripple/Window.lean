module
public import Resonant.Ripple.Operators

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}


structure Window (v : Normal) (M : Cylinder) where
  h : ℝ
  t : Passage.Param
  n : ℕ
  pos : 0 < h
  small : h ≤ 1
  band : meridianK M h n ∈ Icc (Passage.low v) (Passage.high v)

namespace Window

variable (q : Window v M)

def k := meridianK M q.h q.n
def vel := q.h * (q.n : ℝ)
def ratio := (q.t:ℝ) / (2 * M.ρ * q.k)
def center := Passage.aim (Rungs.bulk v M q.h) (q.h * avg (betaZero v M)) q.t q.n

lemma k_eq : q.k = M.ρ * q.vel := by unfold k meridianK vel; ring

lemma center_eq : q.center = -v.a + (M.ρ*q.vel)^2 + q.h * q.t * avg (betaZero v M) := by
  unfold center Passage.aim Rungs.bulk
  rw [← k_eq]
  unfold k
  ring

lemma lower (hv : Calibrated v) : 0 < q.k :=
  (Passage.pos_low hv.2.2.2.2.1).trans_le q.band.1

lemma ratio_eq (hv : Calibrated v) (hm : ModelSmooth M) :
    2*M.ρ^2*q.vel*q.ratio = q.t := by
  rw [show 2*M.ρ^2*q.vel = 2*M.ρ*q.k by rw [q.k_eq]; ring,ratio,
    mul_div_cancel₀ _ (ne_of_gt (mul_pos (mul_pos two_pos hm.1) (q.lower hv)))]

lemma ratio_bound (hv : Calibrated v) (hm : ModelSmooth M) :
    |q.ratio| ≤ 1 / (2*M.ρ*Passage.low v) := by
  have h₀ := Passage.pos_low hv.2.2.2.2.1
  have h₁ := hm.1
  rw [ratio,abs_of_nonneg (div_nonneg q.t.2.1 (mul_pos (by positivity) (q.lower hv)).le)]
  exact div_le_div₀ zero_le_one q.t.2.2 (by positivity)
    (mul_le_mul_of_nonneg_left q.band.1 (by positivity))

end Window

lemma step_limit : Limited (fun q : Window v M => (q.h : ℂ)) :=
  ⟨1,one_pos,fun q => by rw [Complex.norm_real,Real.norm_of_nonneg q.pos.le]; exact q.small⟩

lemma time_limit : Limited (fun q : Window v M => ((q.t:ℝ):ℂ)) :=
  ⟨1,one_pos,fun q => by rw [Complex.norm_real,Real.norm_of_nonneg q.t.2.1]; exact q.t.2.2⟩

lemma ratio_limit (hv : Calibrated v) (hm : ModelSmooth M) :
    Limited (fun q : Window v M => (q.ratio:ℂ)) := by
  have h₀ := Passage.pos_low hv.2.2.2.2.1
  have h₁ := hm.1
  exact ⟨_,show 0 < 1 / (2*M.ρ*Passage.low v) by positivity,fun q => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact q.ratio_bound hv hm⟩

lemma vel_limit (hm : ModelSmooth M) : Limited (fun q : Window v M => (q.vel:ℂ)) := by
  have h₀ := hm.1
  refine ⟨Passage.high v / M.ρ + 1,by unfold Passage.high; positivity,fun q => ?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ q.vel from mul_nonneg q.pos.le (Nat.cast_nonneg _))]
  exact (le_div_iff₀' h₀ |>.mpr (q.k_eq ▸ (show q.k ≤ Passage.high v from q.band.2))).trans
    (le_add_of_nonneg_right zero_le_one)


end Corner.Ripple
