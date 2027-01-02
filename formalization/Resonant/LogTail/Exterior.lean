module
public import Resonant.LogTail.Expense

@[expose] public noncomputable section
namespace Corner.LogTail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}

lemma release (hc : 0 < c) (hC : 0 < C) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r, c*h*Rlog h/2 ≤ r → ∀ t ≥ 0, ∀ s ≥ 0,
      (∀ k : ℕ, 0 < k → r^k * t ≤ (C*k*h)^k * s) → t ≤ h^K * s := by
  filter_upwards [choose_order hC (half_pos hc) K,Strip.log_pos,self_mem_nhdsWithin]
    with h ⟨k,hk,he⟩ hl hp r hr t ht s hs hu
  have hh : 0 < h := hp
  let a := c/2*Rlog h
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a*h ≤ r := by unfold a; linarith
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ha hh) k)
  refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ k) ht).trans
    (hu k hk)).trans ?_
  rw [mul_pow _ h k,mul_pow a h k]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (pow_nonneg hh.le k)) hs).trans_eq (by unfold a; ring)

structure Safe (β : Weight B) (U : Family N) (D : Set (E N)) (L : ℝ) : Prop where
  pos : 0 < L
  low : ∃ a > 0, ∃ A > 0, L * ‖β.density‖ ≤ a ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), Confined B.d D U a A h

lemma safe (β : Weight B) (hv : Calibrated v) (hD : Label B.d D) (hu : Reference v B.d D U) :
    ∃ L, Safe β U D L := by
  obtain ⟨a,ha,A,hA,ht⟩  := Locality.confine B.ok hv hD hu
  let L := a/(‖β.density‖+1)
  have hl : 0 < L := by unfold L; positivity
  exact ⟨L,hl,a,ha,A,hA,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    hl.le).trans_eq (div_mul_cancel₀ _ (by positivity)),ht⟩

lemma Safe.shrink (H : Safe β U D L) (ha : 0 < a) (hl : a ≤ L) : Safe β U D a := by
  obtain ⟨b,hb,A,hA,he,ht⟩ := H.low
  exact ⟨ha,b,hb,A,hA,(mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans he,ht⟩

lemma Safe.exterior (H : Safe β U D L) (hD : Label B.d D) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Crossing.At B U h →
      ∀ b, |b| ≤ L → ∀ u, WMode B.d U β.field (density N) h b u →
      ∀ s ≥ 0, SupLE B.d u s → ∀ x ∈ B.d.closed, x ∉ strip B.d D (c*h*Rlog h) →
        |u x| ≤ h^K * s := by
  obtain ⟨a,ha,A,hA,he,ht⟩ := H.low
  obtain ⟨T⟩ := Outside.collar B.ok
  obtain ⟨b,hb,hb'⟩ := exists_between B.ok.tube.1
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := Locality.cut B.ok hD hr hr' hb'
  obtain ⟨hp,hq⟩ := hf.weights B.ok hD T
  obtain ⟨P,hP,hp'⟩ := weighted_bound (U := U) hp ha he A
  obtain ⟨Q,hQ,hq'⟩ := weighted_bound (U := U) hq ha he A
  have h₀ : Tendsto (fun t : ℝ => A*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0) |>.const_mul A |>.tendsto
  filter_upwards [ht,(LogTail.shrink c).eventually (Iic_mem_nhds zero_lt_one),
    h₀.eventually (Iic_mem_nhds hr),release hc hP K,release hc hQ K] with
    h hi hh hx h₁ h₂ hu l hl u hm s hs hsup x hx' hn
  have hg (y) (hy : y ∈ B.d.closed) (hz : Z B.d U h y ≤ 2*a) :=
    hf.small hD T hx (hi _ hy (by linarith))
  rcases hf.large hD T hh hn with h|h
  · exact h₁ _ h _ (abs_nonneg _) s hs (hp' _ hu (fun _ hy hz => (hg _ hy hz).1) _ hl u hm s hs hsup x hx')
  exact h₂ _ h _ (abs_nonneg _) s hs (hq' _ hu (fun _ hy hz => (hg _ hy hz).2) _ hl u hm s hs hsup x hx')

end Corner.LogTail
