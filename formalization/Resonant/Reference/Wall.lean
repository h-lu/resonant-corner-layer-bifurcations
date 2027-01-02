module
public import Resonant.Reference.Upgrade

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

open Outside
variable {T : Collar d}

structure Wall (d : Data N) (a : ℝ) : Prop where
  pos : 0 < a
  local_data : ∀ y ∈ frontier d.Ω, ∀ s : ℝ, |s| < a →
    coords d (ray d y s) = (y,s) ∧ (ray d y s ∈ d.Ω ↔ 0 < s) ∧
      ContDiffAt ℝ 1 (coords d) (ray d y s)

lemma wall_exists (hd : Geometry d) : ∃ a, Wall d a := by
  obtain ⟨a,ha,h⟩ := coord_radius hd
  exact ⟨a,ha,h⟩

lemma Wall.regular (hw : Wall d a) (hd : Geometry d) (hx : bdryDist d x < a) :
    ContDiffAt ℝ ∞ (coords d) x ∧ gradient (depth d) x = inward d (foot d x) := by
  obtain ⟨he,hr⟩ := foot_ray hd x
  have h := (hw.local_data _ (foot_info hd x).1 _ (hr.trans_lt hx)).2.2
  rw [← he] at h
  exact ⟨coords_reg hd (h.differentiableAt (by simp)),depth_deriv hd (h.differentiableAt (by simp))⟩

lemma Wall.positive (hw : Wall d a) (hd : Geometry d) (hx : bdryDist d x < a) :
    x ∈ d.Ω ↔ 0 < depth d x := by
  obtain ⟨he,hr⟩ := foot_ray hd x
  have h := (hw.local_data _ (foot_info hd x).1 _ (hr.trans_lt hx)).2.1
  rwa [← he] at h

lemma Wall.inside (hw : Wall d a) (hd : Geometry d) (hx : bdryDist d x < a)
    (hc : x ∈ d.closed) : depth d x = bdryDist d x := by
  by_cases hi : x ∈ d.Ω
  · exact (abs_of_pos ((hw.positive hd hx).mp hi)).symm.trans (foot_ray hd x).2
  have hb : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hc,hi⟩
  exact (congrArg Prod.snd (coords_base hd hb)).trans (infDist_zero_of_mem hb).symm

lemma Wall.unit (hw : Wall d a) (hd : Geometry d) (hx : bdryDist d x < a) :
    speedSq (depth d) x = 1 := by
  rw [speed_grad,(hw.regular hd hx).2,inward_norm hd (foot_info hd x).1,one_pow]

lemma Wall.unique (hw : Wall d a) (hd : Geometry d) (hy : y ∈ frontier d.Ω)
    (hs : |s| < a) :
    bdryDist d (ray d y s) = |s| ∧
    ∀ z ∈ frontier d.Ω, dist (ray d y s) z = |s| → z = y := by
  have h := (hw.local_data y hy s hs).1
  have he := (foot_ray hd (ray d y s)).2
  rw [show depth d (ray d y s) = s from congrArg Prod.snd h] at he
  refine ⟨he.symm,fun z hz hdist => ?_⟩
  obtain ⟨t,ht,ha⟩ := nearest_normal hd hz (he.symm.trans hdist.symm)
  have hu := (hw.local_data _ hz t ((ha.trans he.symm).trans_lt hs)).1
  rw [← ht,h] at hu
  exact congrArg Prod.fst hu.symm

lemma separation (hd : Geometry d) (T : Collar d) (x : E N) :
    T.R ≤ infDist x d.surface + bdryDist d x := by
  obtain ⟨hy,he⟩ := foot_info hd x
  have h : T.R ≤ infDist (foot d x) d.surface := by
    rw [hd.isOpen.frontier_eq] at hy
    exact le_of_not_gt fun h => hy.2 (T.local_info _ h).1
  rw [he,dist_comm]
  exact h.trans infDist_le_infDist_add_dist

lemma strip_dist (hd : Geometry d) (hx : x ∈ d.strip) : infDist x d.surface < d.r₀ := by
  obtain ⟨z,hz,r,hr,rfl⟩ := hx
  exact (infDist_le_dist_of_mem hz).trans_lt ((tube_distance hd hz r).trans_lt (abs_lt.mpr hr))

lemma Wall.boundary (hw : Wall d a) (hd : Geometry d) (T : Collar d)
    (hb : 0 < b) (ha : b ≤ a) (hg : d.r₀ + b ≤ T.R) : BoundaryCollar d b := by
  refine ⟨hb,fun y hy n hn s hs => ?_⟩
  have ht : |s| < a := (abs_of_nonneg hs.1).trans_lt (hs.2.trans_le ha)
  obtain ⟨hdist,hu⟩ := hw.unique hd hy ht
  rw [abs_of_nonneg hs.1] at hdist hu
  have he : y - s • n = ray d y s := by rw [ray,inward_eq hd hy hn,smul_neg,sub_eq_add_neg]
  rw [he]
  refine ⟨?_,?_,hdist,hu⟩
  · rcases hs.1.eq_or_lt with h|h
    · rw [← h,ray,zero_smul,add_zero]
      exact frontier_subset_closure hy
    exact subset_closure ((hw.local_data _ hy s ht).2.1.mpr h)
  intro h
  linarith [strip_dist hd h,hs.2,separation hd T (ray d y s)]

end Corner.RefBuild
