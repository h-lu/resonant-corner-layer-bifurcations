module
public import Resonant.SingularPatch.Arc
public import Resonant.FirstTrace.Frame

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

variable {z : ℝ × E k}

lemma uniform_close (hd : Geometry d) (hε : 0 < ε)
    (hv : ∀ y ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry V) (z,y)) (l : ℕ) :
    ∀ᶠ w in 𝓝 z, Close d l ε (V w) (V z) := by
  let D := fun w => V w - V z
  have hu (y : E N) (hy : y ∈ d.closed) :
      ContDiffAt ℝ ∞ (Function.uncurry D) (z,y) :=
    (hv y hy).sub ((hv y hy).comp (f := fun p : (ℝ × E k) × E N => (z,p.2))
      (z,y) (contDiffAt_const.prodMk contDiffAt_snd))
  apply (eventually_all_finite (finite_Iic l)).mpr
  intro j _
  apply hd.compact.eventually_forall_of_forall_eventually
  intro y hy
  exact (FirstTrace.parametric (hu y hy) j).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖iteratedFDeriv ℝ j (D z) y‖ < ε by simpa [D] using hε))

lemma uniform_pair (hd : Geometry d) (hδ : 0 < δ) (hf : ClassicalField d f)
    (hv : ∀ y ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry V) (z,y)) :
    ∀ᶠ w in 𝓝 z, |Pairing d f (V w - V z)| < δ := by
  let c := volume.real d.Ω
  have hc : 0 ≤ c := measureReal_nonneg
  let b := δ/(c+1)
  have hb : 0 < b := by unfold b; positivity
  have hu : ∀ᶠ w in 𝓝 z, ∀ y ∈ d.closed, ‖f y * (V w - V z) y‖ < b := by
    apply hd.compact.eventually_forall_of_forall_eventually
    intro y hy
    have h₁ := (hf.1 _ hy).continuousAt.comp (continuousAt_snd (p := (z,y)))
    have h₂ := (hv y hy).continuousAt
    have h₃ := h₂.comp (f := fun p : (ℝ × E k) × E N => (z,p.2)) (x := (z,y))
      (continuousAt_const.prodMk continuousAt_snd)
    exact (h₁.mul (h₂.sub h₃)).norm.eventually
      (gt_mem_nhds (show ‖f y * (V z - V z) y‖ < b by simpa using hb))
  filter_upwards [hu] with w hw
  have hm : volume d.Ω < ⊤ := (measure_mono subset_closure).trans_lt hd.compact.measure_lt_top
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hm (fun x hx => (hw x (subset_closure hx)).le)).trans_lt ?_
  have he : b * (c+1) = δ := div_mul_cancel₀ _ (by positivity)
  change b*c < δ
  nlinarith

end Corner.SingularPatch
