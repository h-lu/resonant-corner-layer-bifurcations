module
public import Resonant.Mobile.Tracks

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {X Y Z ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {l : Filter ι} {x : X} {p : ι → X} {u : X → Y} {f : ι → X → Y}
  {v : Y → Z} {g : ι → Y → Z} {n k : ℕ}

lemma Tracks.pair {g : ι → X → Z} {v : X → Z} (h : Tracks l p x n f u)
    (h' : Tracks l p x n g v) :
    Tracks l p x n (fun i z => (f i z,g i z)) (fun z => (u z,v z)) := by
  refine ⟨h.here.prodMk h'.here,(h.there.and h'.there).mono fun _ hi =>
    hi.1.prodMk hi.2,fun j hj => ?_⟩
  rw [iteratedFDeriv_prodMk h.here h'.here (by simp)]
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => X) Y Z
  have ht := L.continuous.continuousAt.tendsto.comp
    ((h.atOrder j hj).prodMk_nhds (h'.atOrder j hj))
  exact ht.congr' ((h.there.and h'.there).mono fun _ hi =>
    (iteratedFDeriv_prodMk hi.1 hi.2 (by simp)).symm)

lemma Tracks.map (h : Tracks l p x n f u) (hv : ContDiff ℝ ∞ v) :
    Tracks l p x n (fun i => v ∘ f i) (v ∘ u) :=
  (Tracks.fixed hv.contDiffAt h.value n (Eventually.of_forall fun _ => hv.contDiffAt)).comp h

lemma Tracks.apply {g : ι → X → Y →L[ℝ] Z} {w : X → Y →L[ℝ] Z}
    (h : Tracks l p x n g w) (hf : Tracks l p x n f u) :
    Tracks l p x n (fun i a => g i a (f i a)) (fun a => w a (u a)) :=
  (h.pair hf).map (v := fun z : (Y →L[ℝ] Z) × Y => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

lemma Tracks.mul {f g : ι → X → ℝ} {u v : X → ℝ} (h : Tracks l p x n f u)
    (h' : Tracks l p x n g v) :
    Tracks l p x n (fun i => f i * g i) (u*v) :=
  (h.pair h').map (v := fun z : ℝ × ℝ => z.1*z.2) (contDiff_fst.mul contDiff_snd)

lemma Tracks.eval {f : ι → X → Y →L[ℝ] Z} {u : X → Y →L[ℝ] Z} (h : Tracks l p x n f u)
    (y : Y) : Tracks l p x n (fun i a => f i a y) (fun a => u a y) :=
  h.map (ContinuousLinearMap.apply ℝ Z y).contDiff


end Corner.Mobile
