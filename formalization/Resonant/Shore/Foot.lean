module
public import Resonant.Shore.Reach

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


lemma Chords.foot_cont (H : Chords d C) (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (ht : 2 * |t| * C ≤ 1/2) : ContinuousAt (foot d) (ray d x t) := by
  let z := ray d x t
  have he : foot d z = x := congrArg Prod.fst (H.coords hd hx ht)
  rw [ContinuousAt,he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : ContinuousAt (fun y => (dist z y + dist y x)^2) z := by fun_prop
  have hj : (dist z z + dist z x)^2 < t^2 + ε^2/2 := by
    rw [dist_self,zero_add,ray_dist hd hx,sq_abs]
    exact lt_add_of_pos_right _ (by positivity)
  filter_upwards [hv.eventually (Iio_mem_nhds hj)] with y hy
  obtain ⟨hf,hr⟩ := foot_info hd y
  have h₁ := (dist_triangle z y (foot d y)).trans
    (add_le_add le_rfl (hr.symm.trans_le (infDist_le_dist_of_mem hx)))
  have hu := (H.lower hd hx hf ht).trans (pow_le_pow_left₀ dist_nonneg h₁ 2)
  have hb : t^2 + dist x (foot d y)^2/2 < t^2 + ε^2/2 := hu.trans_lt hy
  rw [dist_comm]
  nlinarith [dist_nonneg (x := x) (y := foot d y)]

lemma Chords.cont (H : Chords d C) (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (ht : 2 * |t| * C ≤ 1/2) : ContinuousAt (RefBuild.coords d) (ray d x t) := by
  let z := ray d x t
  have he : foot d z = x := congrArg Prod.fst (H.coords hd hx ht)
  have hc := H.foot_cont hd hx ht
  obtain ⟨p,hf,hp⟩ := wall_def hd hx
  have hi : ContinuousAt (into p) (foot d z) := by
    rw [he]
    exact (into_reg (k := ∞) (by simpa using hf) hp.nz).continuousAt
  have hi' : ContinuousAt (fun y => inward d (foot d y)) z := by
    apply (hi.comp hc).congr
    have hp' : Defines d p (foot d z) := he.symm ▸ hp
    have hf' : ContDiffAt ℝ ∞ p (foot d z) := he.symm ▸ hf
    filter_upwards [hc.eventually (hp'.around hd hf')] with y hy
    exact ((hy.2 (foot_info hd y).1).inward_eq hd (foot_info hd y).1).symm
  exact hc.prodMk (hi'.inner (continuousAt_id.sub hc))

lemma Chords.avoids (H : Chords d C) (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (ht : 2 * |t| * C ≤ 1/2) (hn : t ≠ 0) : ray d x t ∉ frontier d.Ω := by
  intro h
  exact hn (congrArg Prod.snd ((H.coords hd hx ht).symm.trans (coords_base hd h)))


lemma Chords.oriented (H : Chords d C) (hd : Geometry d) (hC : 0 < C)
    (hx : x ∈ frontier d.Ω) (ht : 2 * |t| * C ≤ 1/2) : ray d x t ∈ d.Ω ↔ 0 < t := by
  by_cases h0 : t = 0
  · subst t
    simpa [ray] using (show x ∉ d.Ω from (hd.isOpen.frontier_eq ▸ hx : x ∈ d.closed \ d.Ω).2)
  let F := fun u : ℝ => ray d x (u*t)
  let T := F '' Ioc (0:ℝ) 1
  have he : ray d x t ∈ T := ⟨1,⟨one_pos,le_rfl⟩,by simp [F]⟩
  have ha : T ⊆ d.Ω ∪ d.closedᶜ := by
    rintro _ ⟨u,hu,rfl⟩
    by_cases h : F u ∈ d.closed
    · refine Or.inl (by_contra fun hn => H.avoids hd hx ?_ (mul_ne_zero hu.1.ne' h0)
        (hd.isOpen.frontier_eq.symm ▸ ⟨h,hn⟩))
      rw [abs_mul,abs_of_pos hu.1]
      exact le_trans (by gcongr; exact mul_le_of_le_one_left (abs_nonneg t) hu.2) ht
    exact Or.inr h
  have hc : Continuous F := by unfold F ray; fun_prop
  have hi := isPreconnected_Ioc.image F (hc.continuousOn (s := Ioc (0:ℝ) 1))
  have hg (a b) (ha' : a ∈ T) (hb : b ∈ T) (hu : a ∈ d.Ω) : b ∈ d.Ω := by
    by_contra hn
    obtain ⟨z,_,h₁,h₂⟩ := hi _ _ hd.isOpen isClosed_closure.isOpen_compl ha
      ⟨a,ha',hu⟩ ⟨b,hb,(ha hb).resolve_left hn⟩
    exact h₂ (subset_closure h₁)
  have hy : Tendsto (fun u : ℝ => (x,u*t)) (𝓝[>] 0) (𝓝 (x,(0:ℝ))) := by
    have hh : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).prodMk_nhds (hh.mul_const t)
  obtain ⟨u,hu,h⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (hy.eventually (local_orientation hd hx))).exists
  have hu' : F u ∈ T := mem_image_of_mem _ hu
  have hs : F u ∈ d.Ω ↔ 0 < t := (h hx).trans (mul_pos_iff_of_pos_left hu.1)
  exact ⟨fun h => hs.mp (hg _ _ he hu' h),fun h => hg _ _ hu' he (hs.mpr h)⟩

end Corner.Shore
