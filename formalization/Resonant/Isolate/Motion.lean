module
public import Resonant.Isolate.Orthogonal

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
variable {flat : Bool} {Y W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup W]

structure UnitAt (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (u : X B) : Prop where
  fixed : Fixed (potential B U h) (reduced B U i h) u
  norm : pair B u u = 1

lemma Center.unit (hc : Center B U h i L A₀ v) : UnitAt B U h i v :=
  ⟨hc.mode.fixed,hc.mode.unit⟩

lemma unit_bound (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hz : ∀ᶠ i in R.l, UnitAt B U (timeH (R.h i) (τ i)) (I i) (z' i)) :
    Cost R false z' ∧ ∃ f : ι → X B, Cost R true f ∧
      ∀ᶠ i in R.l, Forced (potential B U (R.h i)) (z' i) (f i) := by
  have hb := reduced_flat hs he hw ht I
  have hm := potential_flat hs he hw ht
  have hp := pot_cost hs he hw R
  have hq := hm.bounded.add hp
  have hl := hb.add (reduced_center hi)
  simp only [sub_add_cancel] at hq hl
  have hx := fixed_cost hq hl.bounded (hz.mono fun _ h => ⟨h.fixed,h.norm⟩)
  refine ⟨hx,_,(mult_cost hl hx).sub (hm.mul hx),?_⟩
  filter_upwards [hz] with i h'
  have ha : Forced (potential B U (timeH (R.h i) (τ i))) (z' i)
      (reduced B U (I i) (timeH (R.h i) (τ i)) • z' i) := h'.fixed
  simpa only [← neg_sub (potential B U (timeH (R.h i) (τ i))) (potential B U (R.h i)),
    neg_mul,← sub_eq_add_neg] using ha.change (potential B U (R.h i))

lemma almost_line (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (hz : Cost R false z) (hz' : Cost R false z')
    (hf : Cost R true f₀) (hg : Cost R true g₀)
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i))
    (hu : ∀ᶠ i in R.l, Forced (potential B U (R.h i)) (z i) (f₀ i) ∧
      Forced (potential B U (R.h i)) (z' i) (g₀ i) ∧ pair B (z' i) (z' i) = 1 ∧
      0 ≤ pair B (z i) (z' i)) :
    Cost R true (fun i => z' i - z i) := by
  have hr : Cost R true (fun i => residualPart (z i) (z' i)) := by
    apply orth_gain hs he hw (hg.sub (hf.smul (pair_right hz hz'))) hc
    filter_upwards [hu,hc] with i h₁ h₂
    exact ⟨residual_orth h₂.mode.unit _,h₁.2.1.sub (h₁.1.smul _)⟩
  apply Forced.gain (pot_cost hs he hw R) (hg.sub hf) _
    (hu.mono fun _ h => h.2.1.sub h.1)
  apply Cost.of_le ((hr.clm (emb B)).smul (Cost.const R (2:ℝ)))
  filter_upwards [hu,hc] with i h₁ h₂
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact residual_near h₂.mode.unit h₁.2.2.1 h₁.2.2.2


lemma center_bound (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i)) :
    Cost R false z :=
  fixed_cost (pot_cost hs he hw R) (reduced_center hi).bounded
    (hc.mono fun _ h => ⟨h.mode.fixed,h.mode.unit⟩)

lemma movement (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i))
    (hu : ∀ᶠ i in R.l, UnitAt B U (timeH (R.h i) (τ i)) (I i) (z' i) ∧
      0 ≤ pair B (z i) (z' i)) :
    Cost R true (fun i => z' i - z i) := by
  obtain ⟨hz',g,hg,heq⟩ := unit_bound hs he hw ht hi (hu.mono fun _ h => h.1)
  have hz := center_bound hs he hw hi hc
  apply almost_line hs he hw hz hz' (mult_cost (reduced_center hi) hz) hg hc
  filter_upwards [hc,hu,heq] with i h₁ h₂ h₃
  exact ⟨h₁.mode.fixed,h₃,h₂.1.norm,h₂.2⟩

def moment (u : X B) := pair B u (u*u)

lemma moment_change (hz : Cost R false z) (hm : Cost R true (fun i => z' i - z i)) :
    Cost R true (fun i => moment (z' i) - moment (z i)) := by
  have hz' := hm.bounded.add hz
  simp only [sub_add_cancel] at hz'
  have hh := (pair_left hm (hz'.mul hz')).add (pair_right hz
    ((hm.mul hz').add (hm.mul_left hz)))
  apply hh.congr
  refine Eventually.of_forall fun i => ?_
  simp only [moment,sub_mul,mul_sub,map_sub,sub_apply,map_add]
  abel

lemma moment_lower (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i))
    (hu : ∀ᶠ i in R.l, UnitAt B U (timeH (R.h i) (τ i)) (I i) (z' i) ∧
      0 ≤ pair B (z i) (z' i)) :
    ∀ᶠ i in R.l, R.h i ^ A₀ / 2 < moment (z' i) := by
  have hm := moment_change (center_bound hs he hw hi hc) (movement hs he hw ht hi hc hu)
  filter_upwards [hc,small hm A₀ (show (0:ℝ) < 1/2 by norm_num)] with i h₁ h₂
  have hh : R.h i ^ A₀ ≤ moment (z i) := h₁.moment
  rw [Real.norm_eq_abs] at h₂
  linarith only [hh,(abs_lt.mp h₂).1]

end Corner.Isolate
