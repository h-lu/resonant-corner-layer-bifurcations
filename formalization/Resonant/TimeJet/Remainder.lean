module
public import Resonant.Directional.Paths

@[expose] public noncomputable section
namespace Corner.TimeJet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
lemma at_limit {g : ℝ → X} {b : X} (hg : HasDerivAt g b 0)
    (he : ∀ᶠ a in 𝓝 (0:ℝ), ‖g a - g 0‖ ≤ C*|a|) : ‖b‖ ≤ C := by
  apply le_of_tendsto hg.tendsto_slope_zero.norm
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with a ha hn
  have hn' : a ≠ 0 := hn
  rw [zero_add,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_le_iff₀ (abs_pos.mpr hn'),mul_comm]
  exact ha

lemma remainder {g : ℝ → X} (hh : 0 < h)
    (hs : ∀ u ∈ Icc t (t+h), ContDiffAt ℝ 2 g u)
    (hC : ∀ u ∈ Icc t (t+h), ‖deriv (deriv g) u‖ ≤ C) :
    ‖g (t+h) - g t - h • deriv g t‖ ≤ C*h*h := by
  have ha : t ∈ Icc t (t+h) := ⟨le_rfl,by linarith⟩
  have hb : t+h ∈ Icc t (t+h) := ⟨by linarith,le_rfl⟩
  have hpos := (norm_nonneg _).trans (hC t ha)
  let G := fun u : ℝ => g u - u • deriv g t
  have hg (u) (hu : u ∈ Icc t (t+h)) : HasDerivAt G (deriv g u - deriv g t) u := by
    have this := ((hs u hu).differentiableAt (by decide)).hasDerivAt.sub
      ((hasDerivAt_id' u).smul_const (deriv g t))
    rw [one_smul] at this
    exact this
  have hB (u) (hu : u ∈ Icc t (t+h)) : ‖deriv G u‖ ≤ C*h := by
    rw [(hg u hu).deriv]
    apply (convex_Icc t (t+h)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => ((hs v hv).derivWithin (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by decide)) hC ha hu |>.trans
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hpos
  have hu := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hg u hu).differentiableAt) hB ha hb
  have he : g (t+h) - g t - h • deriv g t = G (t+h) - G t := by
    simp only [G,add_smul]
    abel
  rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos hh] at hu
  exact he ▸ hu

lemma differentiated (hh : 0 < h) (hi : Icc t (t+h) ⊆ I)
    (hr : ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I, ContDiffAt ℝ ∞ (m a) t)
    (hu : UniformFirst I m u)
    (hv : UniformFirst I (fun a => deriv (m a)) v)
    (hw : UniformFirst I (fun a => deriv (deriv (m a))) w) (hc : ∀ s ∈ I, ‖w s‖ ≤ C) :
    ‖u (t+h) - u t - h • v t‖ ≤ (1+C)*h*h := by
  have ht := hi (show t ∈ Icc t (t+h) from ⟨le_rfl,by linarith⟩)
  have he := hi (show t+h ∈ Icc t (t+h) from ⟨by linarith,le_rfl⟩)
  apply at_limit (((hu.1 _ he).sub (hu.1 _ ht)).sub ((hv.1 _ ht).const_smul h))
  filter_upwards [hr,increment hw hc] with a ha h₁
  have hs := hr.self_of_nhds
  let g := m a - m 0
  have hg (s) (h : s ∈ Icc t (t+h)) : ContDiffAt ℝ 2 g s :=
    ((ha _ (hi h)).sub (hs _ (hi h))).of_le (by simp)
  have eq (s) (h : s ∈ I) : deriv g s = deriv (m a) s - deriv (m 0) s :=
    deriv_sub ((ha _ h).differentiableAt (by simp)) ((hs _ h).differentiableAt (by simp))
  have hd (s) (h : s ∈ Icc t (t+h)) : ‖deriv (deriv g) s‖ ≤ (1+C)*|a| := by
    have h₂ := ((ha _ (hi h)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)
    have h₃ := ((hs _ (hi h)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)
    have heq : deriv g =ᶠ[𝓝 s] deriv (m a) - deriv (m 0) :=
      (h₂.and h₃).mono fun _ l => deriv_sub (l.1.differentiableAt (by decide))
        (l.2.differentiableAt (by decide))
    rw [heq.deriv_eq,deriv_sub
      ((h₂.self_of_nhds.derivWithin (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt (by decide))
      ((h₃.self_of_nhds.derivWithin (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt (by decide))]
    exact h₁ _ (hi h)
  have h₀ := remainder hh hg hd
  rw [eq t ht,smul_sub] at h₀
  simp only [g,Pi.sub_apply] at h₀
  rw [show (1+C)*h*h*|a| = (1+C)*|a| * h*h by ring]
  refine le_trans (le_of_eq (congrArg norm ?_)) h₀
  simp only [Pi.sub_apply,Pi.smul_apply]
  abel



lemma estimate (hh : 0 < h) (hi : Icc t (t+h) ⊆ I)
    (hr : ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I, ContDiffAt ℝ ∞ (m a) t)
    (hu : UniformFirst I m u)
    (hv : UniformFirst I (fun a => deriv (m a)) v)
    (hw : UniformFirst I (fun a => deriv (deriv (m a))) w) (hc : ∀ s ∈ I, ‖w s‖ ≤ C)
    (hx : ‖u t‖ ≤ a) (hy : ‖u (t+h)‖ ≤ a) :
    h*‖v t‖ ≤ 2*a + (1+C)*h*h := by
  have h₁ := differentiated hh hi hr hu hv hw hc
  have h₂ := norm_le_norm_sub_add (h • v t) (u (t+h) - u t)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at h₂
  linarith only [h₁,h₂,hx,hy,norm_sub_le (u (t+h)) (u t)]

lemma margins (R : Regime ι) (p K C : ℝ) (hc : 0 < C)
    (hab : a < b) : ∃ P : ℝ, ∀ᶠ i in R.l,
      R.h i ^ P ≤ (b-a)*R.h i^p ∧
      2 * R.h i ^ (P+K+1) + (1+C*R.h i^(-C))*R.h i^P*R.h i^P ≤
      R.h i^P*R.h i^K := by
  let P := max (K+C) p + 1
  have hp : p < P := (le_max_right ..).trans_lt (lt_add_one _)
  have hk : K < P-C := by
    have he : K+C < P := (le_max_left ..).trans_lt (lt_add_one _)
    linarith
  refine ⟨P,?_⟩
  filter_upwards [R.pos,shrink_bound R hp 1 (sub_pos.mpr hab),
    shrink_bound R (lt_add_one K) 2 (by norm_num : (0:ℝ) < 1/3),
    shrink_bound R hk C (by norm_num : (0:ℝ) < 1/3),
    shrink_bound R (show K < P by linarith) 1 (by norm_num : (0:ℝ) < 1/3)]
    with i hi h₁ h₂ h₃ h₄
  rw [one_mul] at h₁
  refine ⟨h₁.le,?_⟩
  rw [sub_eq_add_neg,Real.rpow_add hi] at h₃
  rw [add_assoc,Real.rpow_add hi]
  have h : 2 * R.h i^(K+1) + (1+C*R.h i^(-C))*R.h i^P ≤ R.h i^K := by
    linarith only [h₂,h₃,h₄]
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hi.le P)]


end Corner.TimeJet
