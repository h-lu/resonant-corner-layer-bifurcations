module
public import Resonant.ShapeWindow.Shift

@[expose] public noncomputable section
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

def position : Space →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ JetPull.Angles).comp (ContinuousLinearMap.snd ℝ ℝ Slot)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ JetPull.Angles).comp (ContinuousLinearMap.snd ℝ ℝ Slot)))

def embed : Space →L[ℝ] ShapeCut.Box :=
  (0 : Space →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ Slot).prod position)

lemma high (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (H : Window R p) (n : ℕ) :
    Path R p false n (fun i q => tail P S θ α ρ (R.h i) n (0,q.1,q.2.1,q.2.2.1)) := by
  have he := ((H.down.eventually (Ioc_mem_nhdsGT one_pos)).and (wide H)).mono
    fun i hi => shifted h₀ hs hf hk hr hi.1 hi.2 (p i).2.2.1 n
  apply Run.pre embed (f := fun i => tail P S θ α ρ (R.h i) n)
  exact Run.of_iterated (he.mono fun _ hi => hi.1) fun k hk =>
    Cost.of_le (Rate.const R (a := 1) zero_le_one) (he.mono fun _ hi =>
      hi.2 k (hk.trans (Nat.le_succ n)))

lemma polynomial (H : Window R p) (j : ℕ) (hC : 0 < C) :
    Rate R false (fun i => C*(1+|(p i).2.1|)^j) := by
  refine ⟨C*2^j,by positivity,(-1:ℝ),?_⟩
  filter_upwards [H.bound,R.pos,((Trial.widths j).comp R.down).eventually
    (Iic_mem_nhds zero_lt_one)] with i hi hp hw
  have hb : 1+|(p i).2.1| ≤ 2*Trial.width (R.h i) := by linarith [Trial.one_width (R.h i)]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb j)
    hC.le).trans ?_⟩
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div,le_div_iff₀ hp,mul_comm]
  exact hw

end Corner.ShapeWindow
