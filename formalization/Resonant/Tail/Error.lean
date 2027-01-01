module
public import Resonant.Tail.Windows
public import Mathlib.Data.Nat.Find

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

/-- A common tolerance exists without any monotonicity assumption on the estimate. -/
lemma tolerance {P : ℕ → ℝ → Prop} (hp : ∀ ε > 0, ∀ᶠ i in atTop, P i ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ e i ∧ P i (e i) := by
  let b (k : ℕ) : ℝ := 1/(k+1 : ℝ)
  have hb (k) : 0 < b k := by unfold b; positivity
  let r (i : ℕ) := Nat.findGreatest (fun k => P i (b k)) i
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,hp _ (hb k)] with i hi hj
    exact Nat.le_findGreatest (P := fun k => P i (b k)) hi hj
  refine ⟨b ∘ r,tendsto_one_div_add_atTop_nhds_zero_nat.comp hr,?_⟩
  filter_upwards [hp _ (hb 0)] with i hi
  exact ⟨(hb (r i)).le,Nat.findGreatest_spec (P := fun k => P i (b k)) (Nat.zero_le i) hi⟩

lemma narrower (hh : Down H) (hp : p₀ < q) :
    ∀ᶠ i in atTop, H i^q ≤ H i^p₀/2 := by
  have hx := sub_pos.mpr hp
  have ht : Tendsto (fun i => H i^(q-p₀)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hx.ne'] using hh.2.2.rpow_const (Or.inr hx.le)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  have hs : H i^(q-p₀) < 1/2 := hi
  rw [Real.rpow_sub (hh.1 i),div_lt_iff₀ (Real.rpow_pos_of_pos (hh.1 i) _)] at hs
  exact hs.le.trans_eq (by ring)


end Corner.Tail
