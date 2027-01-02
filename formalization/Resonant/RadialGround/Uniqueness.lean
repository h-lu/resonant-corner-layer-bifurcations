module
public import Resonant.RadialGround.Integrating

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

lemma zero_data (hf : Channel N h L V₀ μ f) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hr : r ∈ band) (hv : f r = 0) (hd : deriv f r = 0) : EqOn f 0 band := by
  let a : Line := fun t => (L/t^2+V₀ t-μ)/h^2
  let b : Line := fun t => ((N:ℝ)-1)/t
  let z : Line := fun t => (f t)^2 + (deriv f t)^2
  have he (t) (ht : t ∈ interiorR) : deriv (deriv f) t = a t * f t - b t * deriv f t := by
    have hh' := hf.eqn t ht
    unfold op at hh'
    change -h^2 * (deriv (deriv f) t + b t * deriv f t) + _ = _ at hh'
    unfold a
    rw [div_mul_eq_mul_div,eq_sub_iff_add_eq,eq_div_iff (by positivity)]
    linear_combination -hh'
  have ha : ContinuousOn a band :=
    (((continuousOn_const.div (continuousOn_id.pow 2) (fun _ ht =>
      pow_ne_zero _ (band_pos ht).ne')).add hc).sub continuousOn_const).div_const _
  have hb : ContinuousOn b band := continuousOn_const.div continuousOn_id fun _ ht => (band_pos ht).ne'
  have hc' : ContinuousOn (fun t => |1+a t|+|2*b t|) band :=
    (continuousOn_const.add ha).abs.add (continuousOn_const.mul hb).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  have hz (t) (ht : t ∈ band) : HasDerivAt z
      (2*f t*deriv f t+2*deriv f t*deriv (deriv f) t) t := by
    simpa [z, Pi.add_def, Pi.pow_def] using (((hf.diff ht).hasDerivAt.pow 2).add ((hf.diff' ht).hasDerivAt.pow 2))
  have hp (t) (_ : t ∈ band) : 0 ≤ z t := by unfold z; positivity
  have hZ : EqOn z 0 band := by
    apply propagate (c := C) (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hz t (inner_band ht)).differentiableAt) _ hp hr (by simp [z,hv,hd])
    intro t ht
    rw [(hz t (inner_band ht)).deriv,he t ht]
    exact (norm_estimate _ _ _ _).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hC t (inner_band ht))) (hp t (inner_band ht)))
  intro t ht
  have ht' : (f t)^2 + (deriv f t)^2 = 0 := hZ ht
  change f t = 0
  nlinarith [sq_nonneg (deriv f t)]



lemma channel_sub (hf : Channel N h L V₀ μ f) (hg : Channel N h L V₀ μ g) :
    Channel N h L V₀ μ (f-g) := by
  have hd (r) (hr : r ∈ band) : deriv (f-g) r = deriv f r - deriv g r :=
    deriv_sub (hf.diff hr) (hg.diff hr)
  refine ⟨⟨fun r hr => (hf.reg _ hr).sub (hg.reg _ hr),?_,?_⟩,?_⟩
  · rw [hd _ (by norm_num [band]),hf.left,hg.left,sub_zero]
  · rw [hd _ (by norm_num [band]),hf.right,hg.right,sub_zero]
  intro r hr
  have hb := inner_band hr
  have he : deriv (f-g) =ᶠ[𝓝 r] deriv f - deriv g :=
    (isOpen_Ioo.eventually_mem hr).mono fun _ hs => hd _ (inner_band hs)
  have h₁ := hf.eqn r hr
  have h₂ := hg.eqn r hr
  unfold op at *
  rw [he.deriv_eq,deriv_sub (hf.diff' hb) (hg.diff' hb),hd _ hb,Pi.sub_apply]
  linear_combination h₁ - h₂

lemma left_ne (hf : UnitState N h L V₀ μ f) (hh : 0 < h) (hc : ContinuousOn V₀ band) :
    f (1/2) ≠ 0 := by
  intro hz
  obtain ⟨r,hr,hn⟩ := hf.nonzero
  exact hn (zero_data hf.toChannel hh hc (by norm_num [band]) hz hf.left (inner_band hr))

lemma proportional (hf : UnitState N h L V₀ μ f) (hg : Channel N h L V₀ μ g)
    (hh : 0 < h) (hc : ContinuousOn V₀ band) : ∃ a : ℝ, EqOn g (a • f) band := by
  let a := g (1/2)/f (1/2)
  have hu := channel_sub hg (hf.toChannel.smul a)
  have hv : (g - a • f) (1/2) = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (left_ne hf hh hc),sub_self]
  exact ⟨a,fun _ hr => sub_eq_zero.mp (zero_data hu hh hc
    (by norm_num [band]) hv hu.left hr)⟩

lemma positive (hf : UnitState N h L V₀ μ f) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hp : ∀ r ∈ band, 0 ≤ f r) : ∀ r ∈ band, 0 < f r := by
  intro r hr
  rcases (hp r hr).eq_or_lt with he|he
  · exfalso
    have hd : deriv f r = 0 := by
      rcases hr.1.eq_or_lt with h|h
      · rw [← h,hf.left]
      rcases hr.2.eq_or_lt with h'|h'
      · rw [h',hf.right]
      have hmin : IsLocalMin f r := by
        filter_upwards [Icc_mem_nhds h h'] with s hs
        exact he ▸ hp s hs
      exact hmin.deriv_eq_zero
    exact left_ne hf hh hc (zero_data hf.toChannel hh hc hr he.symm hd
      (show (1/2:ℝ) ∈ band by norm_num [band]))
  exact he


end Corner.RadialGround
