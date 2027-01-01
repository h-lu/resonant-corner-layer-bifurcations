module
public import Resonant.Reference.Nearest

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

def flow (p : Field N) (z : E N × ℝ) := z.1 + z.2 • into p z.1
def frame (p : Field N) (z : E N × ℝ) := (flow p z,p z.1)
def plane (x : E N) := (x,(0:ℝ))

lemma flow_reg (hf : ContDiffAt ℝ ∞ p x) (hn : gradient p x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (flow p) (x,t) :=
  contDiffAt_fst.add (contDiffAt_snd.smul ((into_reg (k := ∞) (by simpa using hf) hn).comp
    (f := Prod.fst) (x,t) contDiffAt_fst))

lemma frame_reg (hf : ContDiffAt ℝ ∞ p x) (hn : gradient p x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (frame p) (x,t) :=
  (flow_reg hf hn t).prodMk (hf.comp (f := Prod.fst) (x,t) contDiffAt_fst)

lemma frame_base (hp : Defines d p x) (hf : ContDiffAt ℝ ∞ p x) :
    Function.Injective (fderiv ℝ (frame p) (x,0)) := by
  have hi := (into_reg (k := ∞) (by simpa using hf) hp.nz).differentiableAt (by simp)
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,(0:ℝ)))
  have hu := hasFDerivAt_snd (𝕜 := ℝ) (p := (x,(0:ℝ)))
  have he := (ht.add (hu.smul (hi.hasFDerivAt.comp _ ht))).prodMk (hp.diff.hasFDerivAt.comp _ ht)
  rw [injective_iff_map_eq_zero]
  rintro ⟨v,t⟩ hv
  have ha : (v+t • into p x, fderiv ℝ p x v) = 0 := by
    simpa using (DFunLike.congr_fun he.fderiv (v,t)).symm.trans hv
  rw [Prod.mk_eq_zero] at ha
  have h := congrArg (fderiv ℝ p x) ha.1
  rw [map_zero,map_add,map_smul,smul_eq_mul,ha.2,zero_add] at h
  have hz := (mul_eq_zero.mp h).resolve_right (into_strict hp).ne
  simpa [hz] using ha.1

lemma frame_right (hd : Geometry d) (hp : Defines d p (foot d x))
    (hf : ContDiffAt ℝ ∞ p (foot d x)) (hc : ContinuousAt (coords d) x) :
    frame p ∘ coords d =ᶠ[𝓝 x] plane := by
  have h : ContinuousAt (foot d) x := hc.fst
  filter_upwards [h.eventually (hp.around hd hf)] with y hy
  have hm := (foot_info hd y).1
  have hn := hy.2 hm
  exact Prod.ext (show foot d y + depth d y • into p (foot d y) = y by
    rw [← hn.inward_eq hd hm]; exact (foot_ray hd y).1.symm) hn.zero

lemma invert_frame (hd : Geometry d) (hp : Defines d p (foot d x))
    (hf : ContDiffAt ℝ ∞ p (foot d x)) (hc : ContinuousAt (coords d) x)
    (hi : Function.Injective (fderiv ℝ (frame p) (coords d x))) :
    ContDiffAt ℝ ∞ (coords d) x ∧
      ∃ G : E N × ℝ → E N × ℝ, G ∘ frame p =ᶠ[𝓝 (coords d x)] id ∧
        coords d =ᶠ[𝓝 x] G ∘ plane := by
  let L := fderiv ℝ (frame p) (coords d x)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  let I := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have h : ContDiffAt ℝ ∞ (frame p) (coords d x) := frame_reg hf hp.nz _
  have he : HasFDerivAt (frame p) (I : E N × ℝ →L[ℝ] E N × ℝ) (coords d x) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let G := h.localInverse he hne
  have hg : G ∘ frame p =ᶠ[𝓝 (coords d x)] id :=
    (h.hasStrictFDerivAt he hne).eventually_left_inverse
  have hr := frame_right hd hp hf hc
  have heq : coords d =ᶠ[𝓝 x] G ∘ plane := by
    filter_upwards [hc.eventually hg,hr] with y hy hz
    exact (Eq.trans (congrArg G hz.symm) hy).symm
  have ht : ContDiffAt ℝ ∞ G (plane x) := by
    rw [← hr.eq_of_nhds]
    exact h.to_localInverse he hne
  exact ⟨(ht.comp (f := plane) x (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq heq,
    G,hg,heq⟩


lemma base_frame (hd : Geometry d) (hx : x ∈ frontier d.Ω) :
    ContDiffAt ℝ ∞ (coords d) x ∧
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.1 ∈ frontier d.Ω → coords d (ray d z.1 z.2) = z := by
  obtain ⟨p,hf,hp⟩ := wall_def hd hx
  have he := coords_base hd hx
  have hc : ContinuousAt (coords d) x := by
    rw [ContinuousAt,he]
    exact foot_limit hd hx
  have hz : foot d x = x := congrArg Prod.fst he
  have hi := invert_frame hd (x := x) (p := p) (by rwa [hz]) (by rwa [hz]) hc
    (by rw [he]; exact frame_base hp hf)
  obtain ⟨h,G,hg,ht⟩ := hi
  rw [he] at hg
  have hu : Tendsto (flow p) (𝓝 (x,(0:ℝ))) (𝓝 x) := by
    simpa [flow] using (flow_reg hf hp.nz 0).continuousAt.tendsto
  refine ⟨h,?_⟩
  filter_upwards [hg,hu.eventually ht,continuousAt_fst.eventually (hp.around hd hf)]
    with ⟨y,t⟩ hg ht hy h
  have hh := hy.2 h
  have hr : ray d y t = flow p (y,t) := by rw [ray,hh.inward_eq hd h]; rfl
  have ha : plane (flow p (y,t)) = frame p (y,t) := Prod.ext rfl hh.zero.symm
  rw [hr,ht,Function.comp_apply,ha]
  exact hg

end Corner.RefBuild
