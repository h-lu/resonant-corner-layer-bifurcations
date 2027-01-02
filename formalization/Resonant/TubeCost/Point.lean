module
public import Resonant.TubeCost.Data

@[expose] public noncomputable section
namespace Corner.TubeCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {Q : ℝ} {F₀ : E N → Line}
open SliceForm (slice weighted_cont weak_cont decompose band_eq)
open RadialCost (potential diagonal radial)
open TangentCost (actual)
variable {P : Params} (H : Ready P v T D U W χ h)

def value (v : Normal) (d : Data N) (W : Coeff N) (h l : ℝ) (p : Field N) (y : E N) :=
  ‖h • tang d y p‖^2 + (potential v d W h y - l) * p y ^ 2

lemma decomposition (hs : Counting.Lower d U c C h) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (l : ℝ) :
    slice d y (Virial.weak d U h l u u) =
      radial d U h l y u + size d (actual d h y u) := by
  have hi := trace_local hs.geom hy hu
  have hj : IntegrableOn (fun r => ‖actual d h y u r‖^2) (window d) :=
    win_int ((TangentCost.actual_cont hs.geom hy hu h).norm.pow 2)
  rw [RadialCost.radial,size,← integral_add (form_int hs hy hi hi l) hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [decompose hs.geom hy hu hu hr,TangentCost.actual_sq hs.geom hy hr,
    real_inner_self_eq_norm_sq,mul_assoc]

namespace Ready
include H
lemma diag_shift (hy : y ∈ D) (he : l ∈ Icc (-P.A) P.gap) :
    |diagonal v d U χ h y - l * amount v d χ h y - (potential v d W h y - l)| ≤
      P.direct * h^2 := by
  have hd := H.diag _ hy
  have hk := H.row _ (H.label.1 hy)
  have ht : |l| ≤ P.A+1 :=
    abs_le.mpr ⟨by linarith [he.1],he.2.trans ((min_le_right _ _).trans
      (le_add_of_nonneg_left P.ha.le))⟩
  have hb : |1 - amount v d χ h y| ≤ P.K*h^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hk.amount_hi)]
    exact hk.close
  rw [show diagonal v d U χ h y - l * amount v d χ h y - (potential v d W h y - l) =
      diagonal v d U χ h y - potential v d W h y + l*(1-amount v d χ h y) by ring,
    Params.direct,add_mul,mul_assoc (P.A+1)]
  refine (abs_add_le ..).trans (add_le_add hd ?_)
  rw [abs_mul]
  exact mul_le_mul ht hb (abs_nonneg _) (by have := P.ha; positivity)

lemma upper (hy : y ∈ D) (hp : Surface.C2 D p) (he : l ∈ Icc (-P.A) P.gap) :
    slice d y (Virial.weak d U h l (trial v T D χ h p) (trial v T D χ h p)) ≤
      (1 + P.right d*h^2) * value v d W h l p y + P.above d*h^2 * p y ^ 2 := by
  obtain ⟨c,C,hs⟩ := H.setup
  have hu := TangentCost.classical H.cal H.geom T H.label H.cut hp h
  have ht := H.row y (H.label.1 hy)
  rw [decomposition hs (H.label.1 hy) hu,RadialCost.trial_energy H.cal H.label hs T hy H.cut hp]
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp (H.diag_shift hy he)).2 (sq_nonneg (p y))
  have hb := TangentCost.trial_upper ht H.label hy hp
  have hr := P.right_pos d
  have hm := mul_le_mul_of_nonneg_right
    (show -P.A-1 ≤ potential v d W h y-l from sub_le_sub (abs_le.mp (H.bounded y hy)).1
      (he.2.trans (min_le_right ..))) (show 0 ≤ P.right d*h^2*p y^2 by positivity)
  unfold Params.above value
  change _ ≤ _ + P.right d*h^2*(_ + _) at hb
  have he' : 0 ≤ P.A * P.right d * h^2 * p y^2 := by have := P.ha; positivity
  linarith only [ha,hb,hm,he']
end Ready

namespace Ready
include H
lemma lower (hy : y ∈ D) (hu : ClassicalField d u) (he : l ∈ Icc (-P.A) P.gap) :
    (1-P.left*h^2)* value v d W h l (amplitude v d χ h u) y ≤
      slice d y (Virial.weak d U h l u u) + P.below*h^2 * mass d y (trace d y u) := by
  obtain ⟨c,C,hs⟩ := H.setup
  have hm := H.label.1 hy
  have ht := H.row y hm
  rw [decomposition hs hm hu]
  have hr := RadialCost.lower H.cal T H.label hs hm H.cut hu ht.amount_lo H.cross H.coerce
    P.hd (he.2.trans (min_le_left ..))
  rw [RayForm.scalar,ite_eq_left hy] at hr
  have hg := TangentCost.lower ht H.label hy hu (half_pos P.hd)
  let f := amplitude v d χ h u
  let e := h • tang d y f
  change ‖e‖^2 - P.left*h^2*(‖e‖^2 + f y^2) - _ ≤ _ at hg
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp (H.diag_shift hy he)).1 (sq_nonneg (f y))
  have h₁ := P.left_pos
  have h₂ := P.ha
  have h₃ := P.direct_pos
  have hn := mul_le_mul_of_nonneg_right
    (show -P.A-1 ≤ potential v d W h y-l from sub_le_sub (abs_le.mp (H.bounded y hy)).1
      (he.2.trans (min_le_right ..))) (show 0 ≤ P.left*h^2*f y^2 by positivity)
  have hf : f y ^ 2 ≤ 2 * mass d y (trace d y u) :=
    amplitude_le H.cal H.geom hm H.cut H.pos hu ht.amount_lo
  have hi := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (P.direct + P.left*(2*P.A + 2))*h^2 by positivity)
  have hj : 0 ≤ P.A * P.left * h^2 * f y^2 := by positivity
  unfold Params.below value
  dsimp only [f,e] at *
  linarith only [hr,hg,ha,hn,hi,hj]

lemma other (hy : y ∈ d.surface) (ho : y ∉ D) (hu : ClassicalField d u)
    (he : l ∈ Icc (-P.A) P.gap) :
    0 ≤ slice d y (Virial.weak d U h l u u) + P.below*h^2 * mass d y (trace d y u) := by
  obtain ⟨c,C,hs⟩ := H.setup
  have ht := H.row y hy
  rw [decomposition hs hy hu]
  have hr := RadialCost.lower H.cal T H.label hs hy H.cut hu ht.amount_lo H.cross H.coerce
    P.hd (he.2.trans (min_le_left ..))
  rw [RayForm.scalar,ite_eq_right ho,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hr
  have h₁ := P.left_pos
  have h₂ := P.ha
  have h₃ := P.direct_pos
  have hn := mass_nonneg H.geom hy (trace d y u)
  have hi : 0 ≤ (P.direct + P.left*(2*P.A + 2)) * h^2 * mass d y (trace d y u) :=
    mul_nonneg (by positivity) hn
  have hj := mul_nonneg (half_pos P.hd).le
    (mass_nonneg H.geom hy (trace d y (rest T D v χ h u)))
  unfold Params.below
  linarith only [hr,hi,hj,SliceForm.size_nonneg d (actual d h y u)]
end Ready

end Corner.TubeCost
