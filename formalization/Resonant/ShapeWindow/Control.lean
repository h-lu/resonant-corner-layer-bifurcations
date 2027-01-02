module
public import Resonant.ShapeWindow.Polynomial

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

lemma low (h₀ : ShapeCut.Chosen P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hr : ρ ∈ P.I) (H : Window R p) (n : ℕ) :
    Path R p false n (fun i q => ShapeTail.finite P S θ α ρ (R.h i) n
      (0,q.1,q.2.1,q.2.2.1)) := by
  apply (initial hs hf hr H n n).congr
  filter_upwards [(H.down.mono_right nhdsWithin_le_nhds).eventually
    (eventually_eventually_nhds.mpr (cut_one h₀ n))] with i hi
  have hc : ContinuousAt (fun q : Space => timeH (R.h i) q.1) (p i) := by
    unfold timeH
    fun_prop
  filter_upwards [hc.eventually hi] with q hq
  apply Finset.sum_congr rfl
  intro j hj
  have he : θ (R.h i * Real.exp q.1 / α j) = 1 := hq j hj
  simp only [term,ShapeCut.sumTerm,scaledTerm,Real.exp_zero,mul_one,he,one_mul]
  rfl

def signal (P : Revolution) (ρ : ℝ) (S : ℕ → ShapeODE.Profile) (θ : Line) (α : ℕ → ℝ)
    (R : Regime ι) (i : ι) (q : Space) :=
  raw P S θ α ρ (timeH (R.h i) q.1) q.2.1 q.2.2.1

lemma path (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (H : Window R p) (n : ℕ) :
    Path R p false n (signal P ρ S θ α R) := by
  have hi := high h₀ hs hf hk hr H n
  have hl := low h₀.toChosen hs hf (hk hr) H n
  have he := coefficient hs hf (hk hr) H n 0
  apply ((Run.const R p n (2:ℝ)).mul (he.add (hi.add hl))).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun q => ?_
  simp only [signal,raw,tail,logBox,Real.exp_zero,mul_one,sub_add_cancel]
  rfl

lemma controlled (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (ht : Tube R u) :
    Controlled R (fun i => ((0:ℝ),u i)) (signal P ρ S θ α R) :=
  fun _ hp n => path h₀ hs hf hk hr (ht.near hp) n

end Corner.ShapeWindow
