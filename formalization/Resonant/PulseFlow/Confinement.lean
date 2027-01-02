module
public import Resonant.PulseLine.Freeze
public import Resonant.Mixed.Moving

@[expose] public noncomputable section
namespace Corner.PulseFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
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

lemma band_time (ht : Tendsto τ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, timeH (R.h i) (τ i) ∈ Icc (R.h i/2) (2*R.h i) := by
  have he := ht.rexp
  rw [Real.exp_zero] at he
  filter_upwards [R.pos,he.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 2))] with i hi hb
  rw [timeH,mul_comm 2,← mul_one_div]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hi.le,mul_le_mul_of_nonneg_left hb.2 hi.le⟩

lemma confined (hh : 0 < h) (hs : 16*h ≤ a)
    (h₀ : SupLE d (F h - V h) (4*h^2))
    (hl : ∀ x ∈ d.closed, Z d V h x ≤ a → x ∈ strip d D (c*h))
    (hx : x ∈ d.closed) (he : Z d F h x ≤ 2*(a/4)) :
    x ∈ strip d D (c*h) := by
  have hi := (abs_le.mp (h₀ _ hx)).1
  rw [Pi.sub_apply] at hi
  apply hl _ hx
  rw [Z,div_le_iff₀ hh] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right hs hh.le,hi,he]

theorem localized (hv : Calibrated v) (hl : Label B.d D) (hV : Reference v B.d D V)
    (ht : Tendsto τ R.l (𝓝[>] 0)) (hb : Tendsto α R.l (𝓝 0))
    (hψ : ∀ᶠ i in R.l, τ i ≤ 2*R.h i ∧ ClassicalField B.d (Y i (τ i)) ∧
      SupLE B.d (Y i (τ i) - V (τ i)) (4*(τ i)^2) ∧
      Mode B.d (τ i) (Y i (τ i)) (α i) (Ψ i) ∧ Realizes B (Ψ i) (e i))
    (hc : Cost R false e) : FlatOnSet R (fun i => B.d.closed \ coreTube B.d D (τ i)) Ψ := by
  obtain ⟨a,ha,c,hc',h⟩ := low_region B.ok hv hl hV
  have hp : 0 < a/4 := by positivity
  intro K
  obtain ⟨n,hn⟩ := times_power hc (K+1)
  have hz := ht.mono_right nhdsWithin_le_nhds
  filter_upwards [hψ,R.pos,hn,ht.eventually h,hb.eventually (Iic_mem_nhds hp),
      ht.eventually eventually_mem_nhdsWithin,
      hz.eventually (Iic_mem_nhds (by positivity : 0 < a/16)),
      ht.eventually (exterior B.ok hl hp hc' n),
      shrink_bound R (lt_add_one K) (2^n) one_pos] with i hi hh he h₀ hb h₁ hr h₂ h₃ x hx
  have ha' := (le_div_iff₀' (by norm_num : (0:ℝ) < 16)).mp hr
  obtain ⟨hi,hf,hs,hm,hx'⟩ := hi
  have hn : SupLE B.d (Ψ i) ‖e i‖ := by
    intro y hy
    rw [hx' ⟨y,hy⟩]
    exact (e i).norm_coe_le_norm _
  refine (h₂ (Y i) hf (fun _ hy => confined h₁ ha' hs h₀ hy)
    _ hb _ hm _ (norm_nonneg _) hn x hx.1 hx.2).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt h₁) hi n) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  rw [one_mul] at h₃
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans h₃.le



lemma multiply (ht : FlatOnSet R (fun i => B.d.closed \ coreTube B.d D (τ i)) Ψ)
    (hr : ∀ᶠ i in R.l, Realizes B (Ψ i) (e i))
    (hz : Cost R false z₀)
    (ho : ∀ᶠ i in R.l, ∀ x : B.d.closed, x.val ∈ coreTube B.d D (τ i) → z₀ i x = 0) :
    Cost R true (fun i => z₀ i * e i) := by
  intro K
  obtain ⟨C,_,hC⟩ := Variation.Growth.finish hz R.scale
  filter_upwards [ht (K+C+1),hC,ho,hr,R.pos,
    shrink_bound R (lt_add_one K) C one_pos] with i ht hi h₁ he hp hk
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg hp.le _)).mpr
  intro x
  rw [ContinuousMap.mul_apply,norm_mul]
  by_cases hh : x.val ∈ coreTube B.d D (τ i)
  · rw [h₁ _ hh,norm_zero,zero_mul]
    exact Real.rpow_nonneg hp.le _
  rw [← he x,Real.norm_eq_abs]
  refine (mul_le_mul (((z₀ i).norm_coe_le_norm x).trans hi)
    (ht _ ⟨x.2,hh⟩) (abs_nonneg _) ((norm_nonneg _).trans hi)).trans ?_
  rw [mul_assoc,← Real.rpow_add hp,show -C + (K+C+1) = K+1 by ring]
  rw [one_mul] at hk
  exact hk.le

lemma path_size (hs : History v d D V p A₀ W₀) (hp : 0 < p.H i)
    (hb : s ∈ Icc (p.H i/2) (2*p.H i)) (hu : Box r₀) :
    SupLE d (base V W₀ i r₀ s - V s) (4*s^2) := by
  rw [base,Pi.add_apply,add_sub_cancel_left]
  have he : SupLE d (W₀ i r₀ s) ((p.H i)^2) := by
    simpa only [SupLE,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (size hs hb r₀ hu).2.1
  have hh := pow_le_pow_left₀ hp.le (show p.H i ≤ 2*s by linarith [hb.1]) 2
  exact fun x hx => (he x hx).trans (by linarith only [hh])

lemma silent (hs : History v B.d D V p A₀ W₀) (hl : Label B.d D)
    (ht : timeH (p.H i) t ∈ Icc (p.H i/2) (2*p.H i))
    (hc : PulseChart.AtTime B p A₀ Ξ i r₀ T t)
    {x : B.d.closed} (hx : x.val ∈ coreTube B.d D (timeH (p.H i) t)) :
    potD B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) (p.H i) t x =
      Z B.d V (timeH (p.H i) t) x / (timeH (p.H i) t)^2 := by
  rw [hc.pot_eq]
  refine (hc.regular.eval x).symm.trans ?_
  have he := congrFun (translated hs r₀ ht) x.val
  simp only [Pi.sub_apply,base,Pi.add_apply,off hs hl ht hx,add_zero] at he
  exact congrArg (fun r => 2*r / timeH (p.H i) t / timeH (p.H i) t ^ 2) he


end Corner.PulseFlow
