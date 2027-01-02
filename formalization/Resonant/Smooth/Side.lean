module
public import Resonant.Smooth.Extension

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
open Blocks
namespace Face
variable {H : Face A} {f : A → ℝ} {x : A}


def dir (H : Face A) (f : A → ℝ) (v x : A) := fderivWithin ℝ f H.above x v

lemma dir_smooth (hf : ContDiffOn ℝ ∞ f H.above) (v : A) :
    ContDiffOn ℝ ∞ (H.dir f v) H.above :=
  (hf.fderivWithin H.unique (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffOn_const

lemma dir_support (H : Face A) (f : A → ℝ) (v : A) :
    tsupport (H.dir f v) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  have hh := (he.filter_mono (nhdsWithin_le_nhds (s := H.above))).fderivWithin_eq
    (𝕜 := ℝ) he.eq_of_nhds
  exact hy (by simp [dir,hh])

lemma dir_compact (H : Face A) (hc : HasCompactSupport f) (v) : HasCompactSupport (H.dir f v) :=
  hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (H.dir_support f v)

def first (H : Face A) (k : ℕ) (f : A → ℝ) (x : A) :=
  if 0 ≤ H.L x then fderivWithin ℝ f H.above x else fderiv ℝ (H.extend k f) x

lemma first_above (k : ℕ) (hf : ContDiffOn ℝ ∞ f H.above) (hx : x ∈ H.above) :
    HasFDerivWithinAt (H.extend k f) (H.first k f x) H.above x := by
  rw [first,ite_eq_left (show 0 ≤ H.L x from hx)]
  exact ((hf.differentiableOn (by simp)) x hx).hasFDerivWithinAt.congr
    (fun _ h => ext_above _ _ h) (ext_above _ _ hx)

lemma first_neg (k : ℕ) (hf : ContDiffOn ℝ ∞ f H.above) (hc : HasCompactSupport f)
    (hx : x ∈ H.neg) :
    HasFDerivAt (H.extend k f) (H.first k f x) x ∧
    ∀ v, H.first k f x v = H.extend k (H.dir f (H.hor v)) x +
      H.extend (k+1) (H.dir f (H.vert v)) x := by
  obtain ⟨s,hs⟩ := tail hc hx
  have he : H.extend k f =ᶠ[𝓝 x] fun y => ∑ i ∈ s, Blocks.weight k i * f (H.T i y) := by
    filter_upwards [H.neg_open.mem_nhds hx,hs] with y hy ht
    exact finite k hy ht
  let G := fun i => Blocks.weight k i • (fderivWithin ℝ f H.above (H.T i x)).comp (H.T i)
  have hh : HasFDerivAt (H.extend k f) (∑ i ∈ s, G i) x := by
    refine (HasFDerivAt.fun_sum (A := fun i y => Blocks.weight k i * f (H.T i y))
      (A' := G) (u := s) ?_).congr_of_eventuallyEq he
    intro i _
    have hti : H.above ∈ 𝓝 (H.T i x) := mem_of_superset
      (H.pos_open.mem_nhds (H.inner_maps i hx))
      (fun _ h => le_of_lt (show 0 < H.L _ from h))
    have ha := ((hf.differentiableOn (by simp) _ (mem_of_mem_nhds hti)).hasFDerivWithinAt).hasFDerivAt hti
    exact (ha.comp x (H.T i).hasFDerivAt).const_mul _
  have hh' : H.first k f x = ∑ i ∈ s, G i := by
    rw [first,ite_eq_right (show H.L x < 0 from hx).not_ge,hh.fderiv]
  rw [hh']
  refine ⟨hh,fun v => ?_⟩
  have ht (v : A) (i) (hi : i ∉ s) : H.T i x ∉ tsupport (H.dir f v) :=
    fun h => hs.self_of_nhds i hi (H.dir_support _ _ h)
  rw [finite _ hx (ht _),finite _ hx (ht _),← Finset.sum_add_distrib,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [G,dir,H.T_apply,weight_step,mul_add,mul_assoc]

lemma first_apply (k : ℕ) (hf : ContDiffOn ℝ ∞ f H.above) (hc : HasCompactSupport f)
    (x v : A) : H.first k f x v = H.extend k (H.dir f (H.hor v)) x +
      H.extend (k+1) (H.dir f (H.vert v)) x := by
  by_cases hx : 0 ≤ H.L x
  · have ha : x ∈ H.above := hx
    rw [first,ite_eq_left hx,ext_above _ _ ha,ext_above _ _ ha]
    simp [dir,hor]
  exact (first_neg k hf hc (show x ∈ H.neg from lt_of_not_ge hx)).2 v

end Face

end Corner.Up

