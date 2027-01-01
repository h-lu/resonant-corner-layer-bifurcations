module
public import Resonant.Reference.Frame

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

lemma local_orientation (hd : Geometry d) (hx : x ∈ frontier d.Ω) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.1 ∈ frontier d.Ω → (ray d z.1 z.2 ∈ d.Ω ↔ 0 < z.2) := by
  obtain ⟨p,hf,hp⟩ := wall_def hd hx
  let L := fderiv ℝ p x
  obtain ⟨w,hw,hw'⟩ := exists_between (into_strict hp)
  have hs := hf.hasStrictFDerivAt hp.diff.hasFDerivAt (by simp)
  have he := hs.isLittleO.def (neg_pos.mpr hw')
  have hu : Tendsto (flow p) (𝓝 (x,(0:ℝ))) (𝓝 x) := by
    simpa [flow] using (flow_reg hf hp.nz 0).continuousAt.tendsto
  have hl : ContinuousAt (fun y => L (into p y)) x :=
    L.continuous.continuousAt.comp (into_reg (k := ∞) (by simpa using hf) hp.nz).continuousAt
  filter_upwards [(hu.prodMk_nhds continuousAt_fst).eventually he,hu.eventually hp.sign,
    continuousAt_fst.eventually (hp.around hd hf),continuousAt_fst.eventually
      (hl.eventually (gt_mem_nhds hw))] with ⟨y,t⟩ ht hu hy hl hy'
  have hh := hy.2 hy'
  change ‖p (flow p (y,t)) - p y - L (flow p (y,t) - y)‖ ≤ -w * ‖flow p (y,t) - y‖ at ht
  have hz : flow p (y,t) - y = t • into p y := add_sub_cancel_left _ _
  rw [hz,hh.zero,sub_zero,map_smul,smul_eq_mul,norm_smul,into_norm hh.nz,
    mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_le] at ht
  have hr : ray d y t = flow p (y,t) := by rw [ray,hh.inward_eq hd hy']; rfl
  change L (into p y) < w at hl
  change ray d y t ∈ d.Ω ↔ 0 < t
  rw [hr,hu]
  rcases lt_or_ge 0 t with ht'|ht'
  · rw [abs_of_pos ht'] at ht
    exact iff_of_true (by nlinarith [mul_lt_mul_of_pos_left hl ht']) ht'
  rw [abs_of_nonpos ht'] at ht
  exact iff_of_false (by nlinarith [mul_le_mul_of_nonpos_left hl.le ht']) (not_lt.mpr ht')

lemma uniform_width {P : E N → ℝ → Prop} (hc : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,(0:ℝ)), P z.1 z.2) :
    ∃ b > 0, ∀ x ∈ K, ∀ t : ℝ, |t| < b → P x t := by
  let Q := fun S : Set (E N) => ∃ b > 0, ∀ x ∈ S, ∀ t : ℝ, |t| < b → P x t
  refine hc.induction_on (p := Q) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro A B hs ⟨b,hb,hB⟩
    exact ⟨b,hb,fun _ hx => hB _ (hs hx)⟩
  · rintro A B ⟨a,ha,hA⟩ ⟨b,hb,hB⟩
    refine ⟨min a b,lt_min ha hb,fun x hx t ht => ?_⟩
    exact hx.elim (fun hu => hA x hu t (lt_min_iff.mp ht).1)
      (fun hu => hB x hu t (lt_min_iff.mp ht).2)
  intro x hx
  obtain ⟨a,ha,hb⟩ := eventually_nhds_iff_ball.mp (h x hx)
  refine ⟨ball x a,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ha),a,ha,fun y hy t ht => hb (y,t) ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hy,ht⟩

lemma coord_radius (hd : Geometry d) :
    ∃ b > 0, ∀ y ∈ frontier d.Ω, ∀ t : ℝ, |t| < b →
      coords d (ray d y t) = (y,t) ∧ (ray d y t ∈ d.Ω ↔ 0 < t) ∧
      ContDiffAt ℝ 1 (coords d) (ray d y t) := by
  let P := fun y t => y ∈ frontier d.Ω →
    coords d (ray d y t) = (y,t) ∧ (ray d y t ∈ d.Ω ↔ 0 < t) ∧
      ContDiffAt ℝ 1 (coords d) (ray d y t)
  suffices ∀ x ∈ frontier d.Ω, ∀ᶠ z in 𝓝 (x,(0:ℝ)), P z.1 z.2 by
    obtain ⟨a,ha,ht⟩ := uniform_width (P := P) (wall_compact hd) this
    exact ⟨a,ha,fun _ hx _ hs => ht _ hx _ hs hx⟩
  intro x hx
  obtain ⟨hc,he⟩ := base_frame hd hx
  obtain ⟨p,hf,hp⟩ := wall_def hd hx
  have hu : Tendsto (flow p) (𝓝 (x,(0:ℝ))) (𝓝 x) := by
    simpa [flow] using (flow_reg hf hp.nz 0).continuousAt.tendsto
  filter_upwards [he,local_orientation hd hx,continuousAt_fst.eventually (hp.around hd hf),
    hu.eventually ((hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with ⟨y,t⟩ he ho hy hc hy'
  have hr : ray d y t = flow p (y,t) := by rw [ray,(hy.2 hy').inward_eq hd hy']; rfl
  exact ⟨he hy',ho hy',hr.symm ▸ hc⟩

end Corner.RefBuild
