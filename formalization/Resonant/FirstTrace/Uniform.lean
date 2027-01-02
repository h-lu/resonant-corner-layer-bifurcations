module
public import Resonant.TimeJet.Tensor
public import Resonant.NormalODE.FrameJet
public import Resonant.FiniteMean.First

@[expose] public noncomputable section
namespace Corner.FirstTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ℝ → X → Y}
    {x : X} {D : Set X} {w₀ : X → Y} {M : ℝ × X → ℝ} {F₁ : ℝ → X → ℝ} {j : ℕ}
    {u₀ : X → ℝ}

def speed (f : ℝ → X → Y) (x : X) := deriv (fun a => f a x) 0

lemma one (hd : IsCompact D)
    (hs : ∀ x ∈ D, ContDiffAt ℝ 1 (Function.uncurry f) (0,x)) :
    UniformFirst D f (speed f) := by
  let V := fun z : ℝ × X => deriv (fun a => f a z.2) z.1
  have hf (x) (hx : x ∈ D) : ContinuousAt V (0,x) := by
    have h₁ : ContDiffAt ℝ 1 (Function.uncurry (fun z : ℝ × X => fun a => f a z.2))
        ((0,x),0) := (hs _ hx).comp (f := fun z : (ℝ × X) × ℝ => (z.2,z.1.2)) (((0:ℝ),x),(0:ℝ))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact ((h₁.fderiv (m := 0) contDiffAt_fst (by simp)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))).continuousAt
  apply of_remainder
  intro ε hε
  have he : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ D,
      DifferentiableAt ℝ (fun a => f a x) a ∧ ‖V (a,x) - speed f x‖ < ε := by
    apply tube hd
    intro x hx
    have h₁ : ContinuousAt (fun z : ℝ × X => V z - speed f z.2) (0,x) :=
      (hf _ hx).sub ((hf _ hx).comp (x := ((0:ℝ),x)) (g := V) (f := fun z : ℝ × X => ((0:ℝ),z.2))
        (continuousAt_const.prodMk continuousAt_snd))
    have h₂ := h₁.norm.eventually (gt_mem_nhds (show ‖V (0,x) - speed f x‖ < ε by
      change ‖speed f x - speed f x‖ < ε
      simpa using hε))
    have ht : near D x ≤ 𝓝 (0,x) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    filter_upwards [((hs _ hx).eventually (by simp)).filter_mono ht,h₂.filter_mono ht]
      with z hz hv
    exact ⟨(hz.comp (f := fun a => (a,z.2)) z.1
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp),hv⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with a ha x hx
  let q := fun b : ℝ => f b x - b • speed f x
  have ht (b) (hb : b ∈ ball (0:ℝ) δ) :
      HasDerivAt q (V (b,x) - speed f x) b := by
    have hd := (h hb x hx).1.hasDerivAt.sub ((hasDerivAt_id' b).smul_const (speed f x))
    rw [one_smul] at hd
    exact hd
  have h₁ := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun b hb => (ht b hb).differentiableAt)
    (fun b hb => (congrArg norm (ht b hb).deriv).le.trans (h hb x hx).2.le)
    (mem_ball_self hδ) ha
  simpa only [q,zero_smul,sub_zero,Real.norm_eq_abs,sub_right_comm (f a x)] using h₁


end Corner.FirstTrace
