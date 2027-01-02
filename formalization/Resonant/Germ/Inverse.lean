module
public import Resonant.Quadratic.Local

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E × Y → Y}

structure Inverse (F G : E × Y → Y) : Prop where
  zero : G 0 = 0
  analytic : ContDiffAt ℝ ω G 0
  right : ∀ᶠ z in 𝓝 (0:E × Y), F (z.1,G z) = z.2
  left : ∀ᶠ z in 𝓝 (0:E × Y), G (z.1,F z) = z.2

def nonlinear (F : E × Y → Y) (z : E × Y) := F z - F (z.1,0) - z.2

lemma derivative_zero (hf : ContDiffAt ℝ ω F 0)
    (ht : ∀ᶠ y in 𝓝 (0:Y), F (0,y) = y) :
    HasFDerivAt (nonlinear F) (0 : E × Y →L[ℝ] Y) 0 := by
  let B := ContinuousLinearMap.inr ℝ E Y
  let A := (ContinuousLinearMap.inl ℝ E Y).comp (ContinuousLinearMap.fst ℝ E Y)
  let L := fderiv ℝ F 0
  have hd : HasFDerivAt F L 0 := (hf.differentiableAt (by simp)).hasFDerivAt
  have hb : L.comp B = ContinuousLinearMap.id ℝ Y :=
    (HasFDerivAt.comp (g := F) (f := B) 0 hd B.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq ht)
  have he := (hd.sub (HasFDerivAt.comp (g := F) (f := A) 0 hd A.hasFDerivAt)).sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:E × Y)))
  have hk : L - L.comp A - ContinuousLinearMap.snd ℝ E Y = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change L z - L (A z) - z.2 = 0
    rw [← map_sub,show z - A z = B z.2 by ext <;> simp [A,B]]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hb z.2)
  rw [hk] at he
  exact he

lemma inverse [CompleteSpace E] [CompleteSpace Y] (hf : ContDiffAt ℝ ω F 0)
    (ht : ∀ᶠ y in 𝓝 (0:Y), F (0,y) = y) :
    ∃ G, Inverse F G := by
  have hz : F 0 = 0 := ht.self_of_nhds
  have h₀ : ContDiffAt ℝ ω (fun z : E × Y => F (z.1,0)) 0 :=
    hf.comp (f := fun z : E × Y => (z.1,0)) 0 (contDiffAt_fst.prodMk contDiffAt_const)
  have hd : ContDiffAt ℝ ω (nonlinear F) 0 := (hf.sub h₀).sub contDiffAt_snd
  obtain ⟨g,hg⟩ := Quadratic.local_solve hd (by simp [nonlinear,show ((0:E),(0:Y)) = 0 from rfl])
    (derivative_zero hf ht)
  let T := fun z : E × Y => (z.1,z.2 - F (z.1,0))
  have hT : ContDiffAt ℝ ω T 0 := contDiffAt_fst.prodMk (contDiffAt_snd.sub h₀)
  have he : T 0 = 0 := by change ((0:E),(0:Y)-F 0) = _; rw [hz,sub_self]; rfl
  refine ⟨g ∘ T,by rw [Function.comp_apply,he,hg.zero],
    ContDiffAt.comp 0 (by rw [he]; exact hg.smooth) hT,?_,?_⟩
  · have h := hT.continuousAt.tendsto
    rw [he] at h
    filter_upwards [h.eventually hg.solves] with z ha
    change g (T z) + (F (z.1,g (T z)) - F (z.1,0) - g (T z)) = _ at ha
    rw [add_sub_cancel] at ha
    exact sub_left_inj.mp ha
  filter_upwards [hg.left] with z ha
  rw [nonlinear,add_sub_cancel] at ha
  exact ha

end Corner.Germ
