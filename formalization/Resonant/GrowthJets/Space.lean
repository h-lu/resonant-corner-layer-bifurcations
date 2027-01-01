module
public import Resonant.BoundaryJets.Estimate
public import Resonant.Travel.Uniform

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

abbrev Derivative (R : Regime ι) (b₀ : Bool) (B : ι → Base N) (Y : ι → Field N) (j : ℕ) :=
  Cost (across R (closed B)) b₀ (fun p => iteratedFDeriv ℝ j (Y p.1) p.2)

structure Tower (R : Regime ι) (b₀ : Bool) (B : ι → Base N) (Y : ι → Field N) (k : ℕ) : Prop where
  reg : ∀ᶠ i in R.l, Smooth (B i).d.closed (Y i)
  bound : ∀ j ≤ k, Derivative R b₀ B Y j

def step (Y : ι → Field N) (j : Fin N) := fun i => Away.dir (Y i) j

lemma zero_iff : Derivative R b₀ B Y 0 ↔ Bound R b₀ (closed B) Y := by
  simp only [Derivative,Bound,Cost,norm_iteratedFDeriv_zero,eval]

lemma of_value (h : ∀ᶠ i in R.l, Smooth (B i).d.closed (Y i))
    (hb : Bound R b₀ (closed B) Y) : Tower R b₀ B Y 0 := by
  exact ⟨h,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ zero_iff.mpr hb⟩

namespace Tower

lemma value (h : Tower R b₀ B Y k) : Bound R b₀ (closed B) Y := zero_iff.mp (h.bound _ (Nat.zero_le _))

lemma down (h : Tower R b₀ B Y (k+1)) : Tower R b₀ B Y k :=
  ⟨h.reg,fun _ hj => h.bound _ (Nat.le_succ_of_le hj)⟩

lemma diff (h : Tower R b₀ B Y (k+1)) (j : Fin N) : Tower R b₀ B (step Y j) k := by
  refine ⟨h.reg.mono fun _ hi => dir_smooth hi j,fun l hl => ?_⟩
  let L := (ContinuousLinearMap.apply ℝ ℝ (standard j) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ)
  refine Cost.of_le (Rate.prod (Rate.const _ (norm_nonneg L))
    (h.bound (l+1) (Nat.succ_le_succ hl)) (Eventually.of_forall fun _ => norm_nonneg _))
    (over_iff.mpr ?_)
  filter_upwards [h.reg] with i hi x hx
  exact dir_norm (hi _ hx) _ j

lemma same (h : Tower R b₀ B Y k) (hr : ∀ᶠ i in R.l, Smooth (B i).d.closed (W i))
    (he : ∀ᶠ i in R.l, ∀ x ∈ (B i).d.Ω, W i x = Y i x) :
    Tower R b₀ B W k := by
  refine ⟨hr,fun j hj => (h.bound j hj).congr (over_iff.mpr ?_)⟩
  filter_upwards [h.reg,hr,he] with i hi hj he x hx
  exact on_closure (B i).ok hx (hj _ hx) (hi _ hx) (eventually_mem_nhdsWithin.mono (he · ·)) j

lemma assemble (hr : ∀ᶠ i in R.l, Smooth (B i).d.closed (Y i))
    (hb : Bound R b₀ (closed B) Y) (hs : ∀ j, Tower R b₀ B (step Y j) k) :
    Tower R b₀ B Y (k+1) := by
  refine ⟨hr,?_⟩
  rintro (_|l) hl
  · exact zero_iff.mpr hb
  have h (s : Finset (Fin N)) : Rate (across R (closed B)) b₀ (fun p =>
      ∑ j ∈ s, ‖iteratedFDeriv ℝ l (step Y j p.1) p.2‖) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,Cost,norm_zero] using Cost.zero (Y := ℝ) (across R (closed B)) b₀
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact Rate.add ((hs j).bound l (by omega)) ih
  exact Cost.of_le (h Finset.univ) (over_iff.mpr (hr.mono fun _ hi _ hx => full_norm (hi _ hx) l))

end Tower

end Corner.GrowthJets
