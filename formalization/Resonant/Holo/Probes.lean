module
public import Resonant.Holo.Amplitude
public import Resonant.Holo.Iterate
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k N l : ℕ} {D : Set X} {S : Set (ComplexAmp k)} {g : X × ComplexAmp k → ℂ}
    {x : X} {y : ComplexAmp k} {t r : ℝ} {T : Set ℝ}

def multi (m : Fin l → X) : (X [×l]→L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun A := A m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => X) ℂ m).continuous

def probe (D : Set X) (l : ℕ) (p : ↥D × (Fin l → X)) :
    C(↥D,X [×l]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  (multi p.2).comp (ContinuousMap.evalCLM ℂ p.1)

lemma separates_probe (D : Set X) [CompactSpace ↥D] (l : ℕ) :
    Separates (V := C(↥D,X [×l]→L[ℝ] ℂ)) (W := ℂ) (probe D l) := by
  intro f g h
  ext y m
  exact h (y,m)

lemma spatial_lines [CompactSpace ↥D] (hu : UniqueDiffOn ℝ D) (ho : IsOpen S)
    (hs : ∀ x ∈ D, ∀ y ∈ S, ContDiffAt ℝ ∞ g (x,y))
    (ha : ∀ x ∈ D, ∀ y ∈ S, DifferentiableAt ℂ (fun a => g (x,a)) y)
    {F : ComplexAmp k → C(↥D,X [×l]→L[ℝ] ℂ)}
    (he : ∀ a ∈ S, ∀ x : ↥D, F a x = jets l g (x.val,a)) :
    Separate S direction (probe D l) F := by
  rintro y i z hz ⟨x,m⟩
  let b := fun w : ℂ => y + w • direction i
  let f := fun p : X × ℂ => g (p.1,b p.2)
  have hb : ContDiff ℂ ∞ b := by unfold b; fun_prop
  have hbr := hb.restrict_scalars ℝ
  have hn : b ⁻¹' S ∈ 𝓝 z := hb.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)
  have hsm : ∀ u ∈ D, ∀ w ∈ b ⁻¹' S, ContDiffAt ℝ ∞ f (u,w) :=
    fun u hu' w hw => (hs u hu' _ hw).comp _ (f := fun p : X × ℂ => (p.1,b p.2))
      (contDiffAt_fst.prodMk (hbr.contDiffAt.comp _ contDiffAt_snd))
  have hdf : ∀ u ∈ D, DifferentiableAt ℂ (fun w => f (u,w)) z :=
    fun u hx => (ha u hx _ hz).comp z (f := b) (hb.differentiable (by simp) z)
  apply (jets_cr hu x.2 _ hn hsm hdf m).congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  change F (b w) x m = _
  rw [he _ hw]
  rfl


end Corner.Holo
