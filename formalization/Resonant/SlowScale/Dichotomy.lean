module
public import Resonant.SlowScale.Bounds

@[expose] public noncomputable section
namespace Corner.SlowScale
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}

def refineAt (R : Regime ι) {l : Filter ι} (h : l ≤ R.l) : Regime ι :=
  ⟨l,R.h,R.down.mono_left h⟩

lemma test {P : ι → Prop} (h : ∀ U : Ultrafilter ι, (U:Filter ι) ≤ R.l →
    ∀ᶠ i in U, P i) : ∀ᶠ i in R.l, P i := by
  by_contra he
  have hh : ∃ᶠ i in R.l, ¬P i := not_eventually.mp he
  obtain ⟨U,hu⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hh)
  have hd : ∀ᶠ i in U, ¬P i :=
    (hu.trans inf_le_right) (show {i | ¬P i} ∈ 𝓟 {i | ¬P i} by simp)
  exact (Ultrafilter.eventually_not.mp hd) (h U (hu.trans inf_le_left))

def Decides (R : Regime ι) :=
  ∀ P : ι → Prop, (∀ᶠ i in R.l, P i) ∨ ∀ᶠ i in R.l, ¬ P i

lemma decides {U : Ultrafilter ι} (h : (U:Filter ι) ≤ R.l) : Decides (refineAt R h) :=
  fun _ => or_iff_not_imp_left.mpr fun hh => Ultrafilter.eventually_not.mpr hh

lemma dichotomy (hd : Decides R) (f : ι → ℝ) :
    Cost R true f ∨ ((∀ᶠ i in R.l, f i ≠ 0) ∧ Cost R false (fun i => (f i)⁻¹)) := by
  by_cases he : ∀ K : ℝ, ∀ᶠ i in R.l, ‖f i‖ ≤ R.h i ^ K
  · exact Or.inl he
  push Not at he
  obtain ⟨K,hK⟩ := he
  have h := (hd fun i => ‖f i‖ ≤ R.h i ^ K).resolve_left (by simpa using hK)
  have hh : ∀ᶠ i in R.l, R.h i ^ K < ‖f i‖ := h.mono fun _ hi => lt_of_not_ge hi
  refine Or.inr ⟨?_,Cost.of_le (Rate.power R (-K)) ?_⟩
  · filter_upwards [R.pos,hh] with i hi hj
    exact norm_pos_iff.mp ((Real.rpow_pos_of_pos hi K).trans hj)
  filter_upwards [R.pos,hh] with i hi hj
  rw [norm_inv,Real.rpow_neg hi.le]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hi K) hj.le

end Corner.SlowScale
