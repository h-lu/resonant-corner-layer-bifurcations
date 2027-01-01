module
public import Resonant.PulseBatch.Grade

@[expose] public noncomputable section
namespace Corner.PulseBatch
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : Letter N} {e : ι}

lemma Fast.ready (hf : Fast K ρ a f) : Ready K f := (hf 0).1

lemma Fast.decay (hf : Fast K ρ a f) : Decay K ρ a f := (hf 0).2

lemma Fast.plain (hf : Fast K ρ a f) : Uniform K a f := fun n => (hf n).plain

lemma Fast.act (hf : Fast K ρ a f) (α : Letter N) : Fast K ρ a (act α f) :=
  fun n => (hf (n+1)).2 α

lemma Fast.lower (hf : Fast K ρ a f) (hb : b ≤ a) : Fast K ρ b f :=
  fun n => (hf n).lower hb

lemma Fast.congr (hf : Fast K ρ a f) (he : LocalEq K f g) : Fast K ρ a g :=
  fun n => (hf n).congr he

lemma Fast.add (hf : Fast K ρ a f) (hg : Fast K ρ a g) : Fast K ρ a (f+g) :=
  fun n => (hf n).add (hg n)

lemma Fast.mul (hf : Fast K ρ a f) (hg : Fast K p b g) : Fast K ρ (a+b) (f*g) :=
  fun n => (hf n).mul (hg n)

lemma Fast.multiplier (hf : Fast K ρ a f) (hu : Slow K ρ b u) :
    Fast K ρ (b+a) (lift u * f) := fun n => (hf n).multiplier (hu n)

lemma Fast.by_coeff (hf : Fast K ρ a f) (hu : Slow K ρ b u) (hc : c ≤ b+a) :
    Fast K ρ c (lift u * f) := (hf.multiplier hu).lower hc

lemma Fast.neg (hf : Fast K ρ a f) : Fast K ρ a (-f) := by
  have h := hf.by_coeff (of_est (const_est K 0 (-1))) (le_of_eq (zero_add _).symm)
  rw [show lift (fun _ _ => (-1:ℝ)) * f = -f by ext; simp [lift]] at h
  exact h

lemma Fast.sub (hf : Fast K ρ a f) (hg : Fast K ρ a g) : Fast K ρ a (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma lift_est (hu : Est K 0 a u) : Uniform K a (lift u : Batch ι N) :=
  fun n => lift_stage (hu n)

lemma Fast.sum {J : Type} {I : Finset J} {F : J → Batch ι N}
    (hf : ∀ i ∈ I, Fast K ρ a (F i)) : Fast K ρ a (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_fast K ρ a
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def lap (f : Batch ι N) : Batch ι N := fun e t h => Lap (f e t h)

lemma lap_formula (hp : ContDiffAt ℝ 2 p y) :
    Lap p y = ∑ i : Fin N, NormalODE.df (NormalODE.df p (axis i)) (axis i) y := by
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold NormalODE.df
  have he := ((hp.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  symm
  exact (DFunLike.congr_fun (he.clm_apply (hasFDerivAt_const (axis i) y)).fderiv
    (axis i)).trans (by simp [axis])

lemma Fast.lap (hf : Fast K ρ a f) : Fast K ρ a (lap f) := by
  have hu (i : Fin N) := (hf.act (some (some i))).act (some (some i))
  apply (Fast.sum (I := Finset.univ) (fun i _ => hu i)).congr
  filter_upwards [hf.ready] with h hh e t x hx
  filter_upwards [((hh e t _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)] with
    ⟨⟨s,r⟩,y⟩ hy
  have ht : ContDiffAt ℝ 2 (f e s r) y :=
    hy.comp (f := fun z => ((s,r),z)) y (contDiffAt_const.prodMk contDiffAt_id)
  simp only [view,Finset.sum_apply]
  exact (lap_formula ht).symm


end Corner.PulseBatch
