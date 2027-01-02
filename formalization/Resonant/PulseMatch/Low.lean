module
public import Resonant.PulseMatch.Leading

@[expose] public noncomputable section
namespace Corner.PulseMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v d p R₁ W₁)

open Zoom
include c₀ in
lemma low_box (htm : Terms p) (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) :
    ∃ a > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r, Box r → ∀ x ∈ d.closed,
      fullZ p d R₁ D h r x ≤ a → x ∈ strip d D (C*h) := by
  by_contra! hn
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ h ∈ Ioo 0 a, ∃ r, Box r ∧ ∃ x ∈ d.closed,
      fullZ p d R₁ D h r x ≤ a ∧ x ∉ strip d D (a⁻¹*h) := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact ((hn a ha _ (inv_pos.mpr ha)).and_eventually (Ioo_mem_nhdsGT ha)).exists.imp
      fun _ hi => hi.symm
  obtain ⟨a,ha,he⟩ := exists_seq_forall_of_frequently he.frequently
  choose τ hτ u hu' X hX hz hbad using he
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have ht := ha.mono_left (Ultrafilter.of_le _)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ i in L, 0 < τ i := Eventually.of_forall fun i => (hτ i).1
  have hh : Tendsto τ L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hτ i).1.le) (fun i => (hτ i).2.le) ht',hp⟩
  obtain ⟨c,hc,C,_,hw⟩ := c₀.weights
  have hl : Limited L (fun i => d.q (X i)/τ i) := by
    refine ⟨(1+C)/c,?_⟩
    filter_upwards [hh.eventually hw,hp,ht'.eventually (Iic_mem_nhds zero_lt_one)]
      with i hi hp ha
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hc]
    have he := (hi _ (subset_wide p d ⟨_,hu' i,rfl⟩) D hD _ (hX i)).1.trans (hz i)
    change c * (1 + |d.q (X i)| / τ i) - C ≤ a i at he
    linarith only [he,show a i ≤ 1 from ha,hc]
  obtain ⟨b,y,r,s,V,hs,hxy⟩ := central_scale hd hh (Eventually.of_forall hX) hl
  have h₀ : Corner.W₀ v d D y s ≤ 0 := by
    have hb : 2 * Corner.W₀ v d D y s ≤ 0 := by
      apply le_of_tendsto_of_tendsto (leading c₀ htm hD hu V hs hu') ht'
      filter_upwards [hxy] with i hi
      rw [← hi]
      exact hz i
    linarith
  have hy : y ∈ D := by
    by_contra hy
    rw [W_value hd hD V.base,ite_eq_right hy] at h₀
    exact (mul_pos (Real.rpow_pos_of_pos (hd.positive _ V.base) _) (Away.upper_pos hv _)).not_ge h₀
  have hm := hs.abs.mul ht'
  rw [mul_zero] at hm
  have hi : ∀ᶠ i in L, |r i| ≤ (a i)⁻¹ := by
    filter_upwards [hm.eventually (Iic_mem_nhds zero_lt_one),ht.eventually eventually_mem_nhdsWithin]
      with i hu hp
    rw [← one_div,le_div_iff₀ hp]
    exact hu
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (hxy.and ((V.stay hd hD).and
    (hp.and hi))).exists
  refine hbad i ⟨b i,h₂.mpr hy,_,abs_le.mp ?_,h₁⟩
  rw [abs_mul,abs_of_pos h₃,mul_comm]
  exact mul_le_mul_of_nonneg_right h₄ h₃.le



end Corner.PulseMatch
