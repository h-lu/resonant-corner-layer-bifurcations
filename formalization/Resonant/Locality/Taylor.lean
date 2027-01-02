module
public import Resonant.Zoom.Physical

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

lemma vanishes {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E N → Y}
    (hf : ContDiffAt ℝ ∞ F y) (hz : ∀ j, iteratedFDeriv ℝ j F y = 0)
    (n : ℕ) : ∀ᶠ x in 𝓝 y, ‖F x‖ ≤ ‖x-y‖^n := by
  have h : F y = 0 := by
    simpa only [iteratedFDeriv_zero_apply,zero_apply] using DFunLike.congr_fun (hz 0) (fun _ => 0)
  induction n generalizing Y with
  | zero =>
    simp only [pow_zero]
    exact hf.continuousAt.norm.eventually (Iic_mem_nhds (by simp [h]))
  | succ n ih =>
    have h₁ : fderiv ℝ F y = 0 := by
      rw [← norm_eq_zero,← norm_iteratedFDeriv_one,hz,norm_zero]
    have hd := ih (hf.fderiv_right (m := ∞) (by simp)) (fun j => by
      rw [← norm_eq_zero,norm_iteratedFDeriv_fderiv,hz,norm_zero]) h₁
    have hr := (hf.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp)
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.and hr)
    filter_upwards [closedBall_mem_nhds y hr] with x hx
    have hh := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := F) (C := ‖x-y‖^n)
      (fun z hz => (hb (closedBall_subset_closedBall (mem_closedBall.mp hx) hz)).2.differentiableAt
        one_ne_zero)
      (fun z hz => (hb (closedBall_subset_closedBall (mem_closedBall.mp hx) hz)).1.trans
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [mem_closedBall,dist_eq_norm] using hz) n))
      (mem_closedBall_self dist_nonneg) (show x ∈ closedBall y (dist x y) from mem_closedBall.mpr le_rfl)
    simpa only [h,sub_zero,pow_succ] using hh

lemma vanish (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y)
    (he : JetEq D f g) (hy : y ∈ D) (n : ℕ) :
    ∀ᶠ x in 𝓝 y, |f x - g x| ≤ ‖x-y‖^n :=
  vanishes (F := f-g) (hf.sub hg) (fun k => by rw [iteratedFDeriv_sub_apply
    (hf.of_le (by simp)) (hg.of_le (by simp)),he y hy k,sub_self]) n
variable {τ : ι → ℝ} {X : ι → E N}

lemma move (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (y : E N) :
    Tendsto (fun i => y+τ i • X i) l (𝓝 y) := by
  simpa only [zero_smul,add_zero] using
    ((hh.mono_right nhdsWithin_le_nhds).smul hx).const_add y

lemma high_order (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y)
    (he : JetEq D f g) (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 x)) (n : ℕ) :
    Tendsto (fun i => (f (y+τ i • X i) - g (y+τ i • X i))/(τ i)^n) l (𝓝 0) := by
  have h : Tendsto (fun i => τ i * ‖X i‖^(n+1)) l (𝓝 0) := by
    simpa only [zero_mul] using (hh.mono_right nhdsWithin_le_nhds).mul (hx.norm.pow (n+1))
  refine squeeze_zero_norm' ?_ h
  filter_upwards [(move hh hx y).eventually (vanish hf hg he hy (n+1)),
    hh.eventually eventually_mem_nhdsWithin] with i hi hp
  have hτ : 0 < τ i := hp
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hτ.le,mul_pow,pow_succ (τ i)] at hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hτ n),div_le_iff₀ (pow_pos hτ n)]
  exact hi.trans_eq (by ring)

lemma normals (he : JetEq D d.q e.q) (hy : y ∈ D) :
    d.κ y = e.κ y ∧ d.normal y = e.normal y := by
  have h : gradient d.q y = gradient e.q y := by
    apply ext_inner_right ℝ
    intro v
    have ht := DFunLike.congr_fun (he y hy 1) (fun _ => v)
    simpa only [iteratedFDeriv_one_apply,inner_gradient_left] using ht
  simp [Data.κ,Data.normal,h]

lemma common_tube (he : JetEq D d.q e.q) (S : Set ℝ) : d.tube D S = e.tube D S := by
  ext x
  constructor
  · rintro ⟨y,hy,r,hr,h⟩
    exact ⟨y,hy,r,hr,h.trans (by rw [Data.atR,Data.atR,(normals he hy).2])⟩
  · rintro ⟨y,hy,r,hr,h⟩
    exact ⟨y,hy,r,hr,h.trans (by rw [Data.atR,Data.atR,(normals he hy).2])⟩
end Corner.Locality
