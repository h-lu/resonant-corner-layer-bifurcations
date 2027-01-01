module
public import Resonant.FiniteMean.Bulk

@[expose] public noncomputable section
namespace Corner.PulseBase
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside Physical RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {T : Collar d} {L : Layout d} {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}

lemma pd_local (he : Y =ᶠ[𝓝 x] Z) (e : E N) : pd Y e x = pd Z e x := by
  funext s
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun y => Y y s) =ᶠ[𝓝 x] fun y => Z y s from he.mono fun _ hi => congrFun hi s)) e

lemma mixed_local (he : Y =ᶠ[𝓝 x] Z) (ρ : Field N) : mixed ρ Y x = mixed ρ Z x := by
  have hr : rd Y 1 =ᶠ[𝓝 x] rd Z 1 :=
    he.mono fun _ hi => congrArg (iteratedDeriv 1) hi
  rw [RefBuild.mixed,RefBuild.mixed,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.mul_apply,hr.eq_of_nhds,pd_local hr]

lemma slow_local (he : Y =ᶠ[𝓝 x] Z) : slow Y x = slow Z x := by
  rw [slow,slow,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => pd_local ?_ _
  exact he.eventuallyEq_nhds.mono fun _ hi => pd_local hi _

lemma source_local (he : ∀ i, A i =ᶠ[𝓝 x] B i) (ρ p : Field N) (j : ℕ) :
    source ρ p A j x = source ρ p B j x := by
  have hc : cross A j x = cross B j x := by
    rw [cross,cross,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply,(he _).eq_of_nhds]
  simp only [source,Pi.sub_apply,Pi.add_apply,hc,mixed_local (he j)]
  split
  · rfl
  rw [slow_local (he _)]

def patch (S : Set (E N)) (A B : Coeff N) : Coeff N :=
  fun i => blend S (A i) (B i)

lemma step_local (he : ∀ i, W i =ᶠ[𝓝 x] A i)
    (ha : act (A 0) (A (i+1)) x = source ρ p A i x) :
    act (W 0) (W (i+1)) x = source ρ p W i x := by
  rw [source_local he,← ha,act,act,(he 0).eq_of_nhds,(he (i+1)).eq_of_nhds]


end Corner.PulseBase
