module
public import Resonant.Zoom.Pull

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}



def Around (x : E N) (f : Field N) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

lemma around_normal (hd : Geometry d) (hy : y ∈ d.surface) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ d.normal z := by
  have hp : 0 < ‖_root_.gradient d.q y‖ := hd.positive y hy
  have hg := hd.gap_smooth y hy.1
  have hn := (smooth_grad (k := ∞) (hg.of_le (by simp))).continuousAt.norm.eventually_ne hp.ne'
  filter_upwards [hd.isOpen.eventually_mem (hd.2.2.2.2.2.2.1 hy),hn] with z hz he
  have hd' := smooth_grad (k := ∞) ((hd.gap_smooth _ (subset_closure hz)).of_le (by simp))
  exact ((hd'.norm ℝ (norm_ne_zero_iff.mp he)).inv he).smul hd'

lemma project_smooth (hn : ContDiffAt ℝ ∞ d.normal y) (v : E N) :
    ContDiffAt ℝ ∞ (Function.uncurry (project d)) (y,v) := by
  have ht : ContDiffAt ℝ ∞ (fun z : E N × E N => d.normal z.1) (y,v) :=
    hn.comp (f := (Prod.fst : E N × E N → E N)) (y,v) contDiffAt_fst
  exact contDiffAt_snd.sub ((ht.inner ℝ contDiffAt_snd).smul ht)

lemma cov_reg (hn : ContDiffAt ℝ ∞ d.normal y) (hf : ContDiffAt ℝ ∞ f y)
    (n : ℕ) (v : Fin n → E N) : ContDiffAt ℝ ∞ (fun z => cov d f n z v) y := by
  let l : Filter Unit := pure ()
  have hp : Projecting l (fun _ => y) y (fun _ => Function.uncurry (project d))
      (Function.uncurry (project d)) := fun a b ht k =>
    Germ.fixed (tendsto_const_nhds.prodMk_nhds ht)
      (Eventually.of_forall fun _ => project_smooth hn _) (project_smooth hn b)
  have h := ten_germ tendsto_const_nhds hp
    (fun k => Germ.fixed tendsto_const_nhds (Eventually.of_forall fun _ => hf) hf)
    (tendsto_const_nhds (x := v)) 0
  simp_rw [← ten_cov]
  exact h.smooth.comp (f := fun z => (z,v)) y (contDiffAt_id.prodMk contDiffAt_const)

lemma cov_congr (d : Data N) (he : f =ᶠ[𝓝 y] g) (n : ℕ) (v : Fin n → E N) :
    cov d f n y v = cov d g n y v := by
  induction n generalizing y with
  | zero => exact he.eq_of_nhds
  | succ n ih =>
    simp only [cov]
    have h : (fun z => cov d f n z (fun i => project d y (v i.succ))) =ᶠ[𝓝 y]
        fun z => cov d g n z (fun i => project d y (v i.succ)) :=
      he.eventuallyEq_nhds.mono fun z hz => ih hz _
    rw [h.fderiv_eq]

lemma cov_minus (hn : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ d.normal z)
    (hf : Around y f) (hg : Around y g) (n) (v : Fin n → E N) :
    cov d (f-g) n y v = cov d f n y v - cov d g n y v := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    let w := fun i : Fin n => project d y (v i.succ)
    have he : (fun z => cov d (f-g) n z w) =ᶠ[𝓝 y]
        fun z => cov d f n z w - cov d g n z w := by
      filter_upwards [hn.eventually_nhds,Eventually.eventually_nhds hf,
        Eventually.eventually_nhds hg] with z hz hf' hg'
      exact ih hz hf' hg' w
    have hd (u : Field N) (h : Around y u) :=
      (cov_reg hn.self_of_nhds (Eventually.self_of_nhds h) n w).differentiableAt (by simp)
    simp only [cov]
    rw [he.fderiv_eq,fderiv_fun_sub (hd f hf) (hd g hg),sub_apply]

lemma cov_le (d : Data N) (f : Field N) (n) (y : E N) (I : Fin n → Fin N) :
    |cov d f n y (fun i => standard (I i))| ≤ covNorm d f n y := by
  rw [covNorm,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact Finset.single_le_sum (f := fun J : Fin n → Fin N =>
    (cov d f n y (fun i => standard (J i)))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ I)

end Corner.Zoom

