module
public import Resonant.PhaseCount.Descent

@[expose] public noncomputable section
namespace Corner.PhaseCount
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
variable {q : E k → ℝ} {i : Fin k} {j₀ : Fin 3} {P : PhaseEnergy}

/-- Descend on a closed strip of energies with no critical point. -/
def regularBand (q : E k → ℝ) (a b : ℝ) :=
  ∀ x, q x ∈ Icc a b → gradient q x ≠ 0

def domain (q : E k → ℝ) (b : ℝ) := box k ∩ q ⁻¹' Iic b

lemma Energy.compact (h : Energy q) (b : ℝ) : IsCompact (domain q b) :=
  compact_box.inter_right (isClosed_Iic.preimage h.smooth.continuous)

lemma Energy.strict (h : Energy q) (hr : regularBand q a b) :
    ∃ t : ℝ, ∀ x ∈ domain q b, q (step q t x) < a ∨ q (step q t x) < q x := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ domain q b, 0 < t →
      q (step q t x) < a ∨ q (step q t x) < q x := by
    apply (h.compact b).eventually_forall_of_forall_eventually
    intro x hx
    by_cases ha : q x < a
    · have hh : q (step q 0 x) < a := by rwa [step_zero]
      filter_upwards [((h.smooth.continuous.comp h.motion).tendsto (0,x)).eventually
        (gt_mem_nhds hh)] with p hp _
      exact .inl hp
    filter_upwards [h.decreases (hr x ⟨le_of_not_gt ha,hx.2⟩)] with p hp ht
    exact .inr (hp ht)
  obtain ⟨t,hp,ht⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  exact ⟨t,fun x hx => hp x hx ht⟩

lemma Energy.fixed (h : Energy q) (hr : regularBand q a b) :
    ∃ t : ℝ, ∃ δ > (0:ℝ), ∀ x, q x ≤ b →
      q (step q t x) < a ∨ q (step q t x) ≤ q x - δ := by
  obtain ⟨t,ht⟩ := h.strict hr
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ domain q b,
      q (step q t x) < a ∨ q (step q t x) < q x - δ := by
    apply (h.compact b).eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun z : ℝ × E k => q (step q t z.2)) :=
      h.smooth.continuous.comp (h.motion.comp (continuous_const.prodMk continuous_snd))
    rcases ht x hx with hl|hl
    · filter_upwards [(hc.tendsto (0,x)).eventually (gt_mem_nhds hl)] with p hp
      exact .inl hp
    have hd := ((h.smooth.continuous.comp continuous_snd).sub
      (continuous_fst (X := ℝ) (Y := E k))).sub hc
    have hp : 0 < q x - (0:ℝ) - q (step q t x) := by linarith
    filter_upwards [(hd.tendsto (0,x)).eventually (lt_mem_nhds hp)] with p hp
    exact .inr (sub_pos.mp hp)
  obtain ⟨δ,hp,hδ⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  refine ⟨t,δ,hδ,fun x hx => ?_⟩
  have hw := hp (rep x) ⟨cell_sub (rep_mem x),show q (rep x) ≤ b by rwa [wrap h.periods]⟩
  have hq : q (step q t (rep x)) = q (step q t x) := wrap (step_periodic h.periods t) x
  rw [hq,wrap h.periods] at hw
  exact hw.imp_right le_of_lt

lemma Energy.deform (h : Energy q) (hr : regularBand q a b) (hab : a ≤ b) :
    ∃ D : E k → E k, Continuous D ∧ (∀ x i, D (x + axis i) = D x + axis i) ∧
      ∀ x, q x ≤ b → q (D x) < a := by
  obtain ⟨t,δ,hδ,ht⟩ := h.fixed hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have hl : b - n * δ < a := by linarith [(div_lt_iff₀ hδ).mp hn]
  let D := step q t
  have hc : Continuous D := h.motion.comp (continuous_const.prodMk continuous_id)
  refine ⟨D^[n],hc.iterate n,?_,?_⟩
  · intro x i
    have he : Function.Commute D (fun y => y + axis i) := by
      intro y
      change step q t (y + axis i) = step q t y + axis i
      rw [step,step,lift_periodic h.periods i,add_right_comm]
    exact he.iterate_left n x
  intro x hx
  have hq (m : ℕ) : q (D^[m] x) < a ∨ q (D^[m] x) ≤ b - m * δ := by
    induction m with
    | zero => exact .inr (by simpa)
    | succ m ih =>
      have hw : q (D^[m] x) ≤ b := by
        rcases ih with ih|ih
        · exact ih.le.trans hab
        exact ih.trans (sub_le_self _ (by positivity))
      rw [Function.iterate_succ_apply']
      rcases ht _ hw with he|he
      · exact .inl he
      change q (D (D^[m] x)) ≤ _ at he
      rcases ih with ih|ih
      · exact .inl (by linarith)
      exact .inr (by rw [Nat.cast_succ]; linarith)
  exact (hq n).elim id (fun hu => hu.trans_lt hl)

end Corner.PhaseCount
