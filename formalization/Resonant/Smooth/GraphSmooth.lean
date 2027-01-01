module
public import Resonant.Smooth.Definer

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


variable {q : Field N}

lemma implicit_shift (hq : ContinuousAt q x) (hz : x + q x • e = a)
    (hf : ContDiffAt ℝ ∞ f a) (h₀ : f a = 0) (he : fderiv ℝ f a e ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, f (y + q y • e) = 0) : ContDiffAt ℝ ∞ q x := by
  let L := fderiv ℝ f a
  let b := (L e)⁻¹ • e
  let F := fun y => y + (f y - L (y-a)) • b
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have h₁ : ContDiffAt ℝ ∞ F a :=
    contDiffAt_id.add ((hf.sub (L.contDiff.contDiffAt.comp a
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have h₂ : HasFDerivAt F (I : E N →L[ℝ] E N) a := by
    have hl : HasFDerivAt (fun y => L (y-a)) L a := by
      simpa [Function.comp_def] using L.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
    have hh := (hasFDerivAt_id (𝕜 := ℝ) a).add
      (((hf.differentiableAt (by simp)).hasFDerivAt.sub hl).smul_const b)
    change HasFDerivAt F (ContinuousLinearMap.id ℝ (E N) + (L - L).smulRight b) a at hh
    simpa [I] using hh
  have h₃ : F a = a := by simp [F,h₀]
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  let U := h₁.localInverse h₂ hn
  have hu : ContDiffAt ℝ ∞ U a := h₃ ▸ h₁.to_localInverse h₂ hn
  have hr : ∀ᶠ z in 𝓝 a, U (F z) = z := (h₁.hasStrictFDerivAt h₂ hn).eventually_left_inverse
  let P := fun y => y + q y • e
  have ht : Tendsto P (𝓝 x) (𝓝 a) :=
    hz ▸ (continuousAt_id.add (hq.smul (continuousAt_const (y := e)))).tendsto
  let G := fun y => y - L (y-a) • b
  have hG : ContDiffAt ℝ ∞ G x :=
    contDiffAt_id.sub ((L.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)).smul contDiffAt_const)
  have heq : F ∘ P =ᶠ[𝓝 x] G := by
    filter_upwards [hs] with y hy
    simp only [Function.comp_apply,F,P,G,hy,zero_sub,neg_smul,add_sub_right_comm y (q y • e) a,
      map_add,map_smul,smul_eq_mul,add_smul]
    have h : (q y * L e) • b = q y • e := by
      unfold b
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ he,mul_one]
    rw [h]
    abel
  have he' : G x = a := heq.eq_of_nhds.symm.trans (by rw [Function.comp_apply,show P x = a from hz,h₃])
  have hP : ContDiffAt ℝ ∞ P x := by
    have h : ContDiffAt ℝ ∞ U (G x) := by rwa [he']
    refine (h.comp x hG).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually hr,heq] with y hy hy'
    rw [Function.comp_apply,← hy',Function.comp_apply,hy]
  refine ((L.contDiff.contDiffAt.comp x (hP.sub contDiffAt_id)).div
    (contDiffAt_const (c := L e)) he).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => by
    simp [P,div_eq_mul_inv,show L e ≠ 0 from he]

lemma Definer.around (h : Definer d a e q) (hd : Geometry d) :
    ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ q y := by
  let P := fun y => y + q y • e
  have ht : Tendsto P (𝓝 a) (𝓝 a) := by
    simpa [h.zero,P] using! (continuousAt_id.add
      (h.smooth.continuousAt.smul (continuousAt_const (y := e)))).tendsto
  have h₁ := (h.smooth.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by decide)
  filter_upwards [h₁,ht.eventually h₁,ht.eventually h.side.eventually_nhds,
    (h.front hd).eventually_nhds] with y hy hu hs hy'
  have hp : P y ∈ frontier d.Ω := hy'.self_of_nhds
  obtain ⟨v,f,hf,hz,hn,hmem,_⟩ := hd.domain.2.2.2 _ hp
  have he : fderiv ℝ f (P y) e ≠ 0 := by
    intro he'
    have hh := same_tangent (hu.differentiableAt (by decide)) (hf.differentiableAt (by simp))
      (boundary_zero hd hp hu.continuousAt hs) hz hn
      ((hs.and hmem).mono fun _ h => h.1.symm.trans h.2) he'
    rw [h.transv (hu.differentiableAt (by decide))] at hh
    norm_num at hh
  refine implicit_shift hy.continuousAt (e := e) rfl hf hz he ?_
  have hc : ContinuousAt P y := continuousAt_id.add (hy.continuousAt.smul continuousAt_const)
  filter_upwards [hy',hc.eventually hmem.eventually_nhds,hc.eventually
    ((hf.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by decide))] with z hz₁ hz₂ hz₃
  exact boundary_zero hd hz₁ hz₃.continuousAt hz₂

end Corner.Up

