module
public import Resonant.Mixed.Order

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


lemma commute (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (τ i)) (v w : ι → Y) :
    ∀ᶠ i in R.l, step (step f v) w i =ᶠ[𝓝 (τ i)] step (step f w) v i := by
  filter_upwards [hs] with i hi
  filter_upwards [(hi.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
  have h := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (u : ι → Y) : fderiv ℝ (step f u i) y =
      (ContinuousLinearMap.apply ℝ Z (u i)).comp (fderiv ℝ (fderiv ℝ (f i)) y) :=
    ((ContinuousLinearMap.apply ℝ Z (u i)).hasFDerivAt.comp y h.hasFDerivAt).fderiv
  change fderiv ℝ (step f v i) y (w i) = fderiv ℝ (step f w i) y (v i)
  rw [he,he]
  exact hy.isSymmSndFDerivAt (by simp) _ _

variable {σ : ι → W} {F : ι → Y × W → Z}

def onRight (F : ι → Y × W → Z) (τ : ι → Y) := fun i w => F i (τ i,w)
def fstStep (F : ι → Y × W → Z) (v : ι → Y) := step F (fun i => (v i,0))
def sndStep (F : ι → Y × W → Z) (v : ι → W) := step F (fun i => (0,v i))

lemma right_step (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (F i) (τ i,σ i)) (v : ι → W) :
    ∀ᶠ i in R.l, onRight (sndStep F v) τ i =ᶠ[𝓝 (σ i)] step (onRight F τ) v i := by
  filter_upwards [hs] with i hi
  have hc : ContinuousAt (fun x => (τ i,x)) (σ i) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (nearby hi)] with y hy
  have hd := hy.hasFDerivAt.comp y ((hasFDerivAt_const (𝕜 := ℝ) (τ i) y).prodMk (hasFDerivAt_id y))
  exact (DFunLike.congr_fun hd.fderiv (v i)).symm

lemma Run.from_product (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (F i) (τ i,σ i))
    (hw : Path R σ b n (onRight F τ))
    (hv : ∀ k, k+1 = n → ∀ v, Cost R false v →
      Path R (fun i => (τ i,σ i)) b k (fstStep F v)) :
    Path R (fun i => (τ i,σ i)) b n F := by
  induction n generalizing F with
  | zero => exact ⟨hs,hw.val⟩
  | succ n ih =>
    have hL := hv n rfl
    have hR (v : ι → W) (hc : Cost R false v) :
        Path R (fun i => (τ i,σ i)) b n (sndStep F v) := by
      apply ih (hs.mono fun _ hi =>
        (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
        ((hw.next hc).congr (right_step hs v))
      rintro k rfl u hu
      exact ((hL u hu).next ((Cost.zero (Y := Y) R false).prod hc)).congr
        (commute hs (fun i => (0,v i)) (fun i => (u i,0)))
    refine ⟨hs,hw.val,fun v hc => ?_⟩
    have hl := hL (Prod.fst ∘ v) (hc.clm (ContinuousLinearMap.fst ℝ Y W))
    have hr := hR (Prod.snd ∘ v) (hc.clm (ContinuousLinearMap.snd ℝ Y W))
    apply Run.test (Run.congr (hl.add hr) _)
    refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
    simp only [fstStep,sndStep,step,Function.comp_apply,← map_add,Prod.mk_add_mk,
      add_zero,zero_add]

end Corner.Mixed
