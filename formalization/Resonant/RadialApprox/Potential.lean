module
public import Resonant.RadialApprox.Parity

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B₀ θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}
open ShellInvariant
variable {D : Built v (0 : Field N) R} {η ψ ϕ : Line} {M₀ : ℝ}

lemma band_mem (hd : Geometry ((shell N).mean p)) (C : Collar ((shell N).mean p))
    (hy : y ∈ sphere N) (ht : |t| ≤ 1/5) :
    (1+t) • y ∈ RefBuild.band ((shell N).mean p) := by
  have hy' : y ∈ ((shell N).mean p).surface := by rwa [zero_set]
  rw [← atR hy]
  exact at_band hd C hy' ht

lemma jet (hd : Geometry ((shell N).mean p)) (D : Built v p U) (l : ℕ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ sphere N, ∀ t : ℝ, |t| ≤ 1/5 →
      |Z ((shell N).mean p) U h ((1+t) • y) -
        2 * RefBuild.trunc l h (value D.W ((1+t) • y) (t/h))| ≤ c * h^(l+1) := by
  obtain ⟨c,hc,he⟩ := (((D.prelim hd).inner l) 0).2
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h he hh y hy t ht
  change 0 < h at hh
  have hx := band_mem hd D.B.T hy ht
  have hw := he _ hx
  have hρ : D.B.T.ρ ((1+t) • y) = t := by
    rw [← atR hy]
    exact (D.B.T.inverse y (by rwa [zero_set]) t (ht.trans_lt D.B.T.radius)).1
  simp only [Pi.sub_apply,RefBuild.inside,innerSum,hρ] at hw
  rw [show (l:ℝ)+2 = ((l+1+1:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_succ] at hw
  rw [Z,show ∀ a b w : ℝ, 2*(a-b)/h-2*w = 2*(a-(b+h*w))/h by
    intros; field_simp; ring,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos hh,div_le_iff₀ hh]
  linarith only [hw]

lemma potential_jet (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ 1/5 →
      |potential R h (1+t) - 2 * (v.lower (t/h) + h * ((1+t)⁻¹ * firstLine D (t/h)))|
        ≤ c * h^2 := by
  obtain ⟨c,hc,he⟩ := jet (geometry hN) D 1
  have hy := Harmonic.pole_mem (N := N) (by omega)
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with h hh t ht
  have hx := band_region D.B.T (band_mem (geometry hN) D.B.T hy ht)
  have hp : 0 < 1+t := by linarith [(abs_le.mp ht).1]
  have h₀ := lead (geometry hN) D.inner hx
  have h₁ := first_factor hN hv D hx
  rw [norm_smul,unit_iff.mp hy,mul_one,Real.norm_of_nonneg hp.le] at h₁
  have hs := hh _ hy t ht
  simp only [RefBuild.trunc,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,RefBuild.value,pow_zero,pow_one,one_mul,zero_add,h₀,h₁,
    Z,Data.mean,Pi.zero_apply,sub_zero] at hs
  exact hs

end Corner.RadialApprox
