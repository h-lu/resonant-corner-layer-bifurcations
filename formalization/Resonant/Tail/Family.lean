module
public import Resonant.Tail.Mean

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

@[simp] lemma next (n i : ℕ) : index n (i+1) = index n i + 1 := rfl

lemma family (hf : PulseFamily d D U γ ρ Y p) (n : ℕ) :
    PulseFamily d D U γ ρ Y (cut p n) := by
  obtain ⟨⟨a,b,ha,hb,h⟩,⟨w,hw,hm⟩,hd,he,hc⟩ := hf
  refine ⟨⟨a,b,ha,hb,fun i => h (index n i)⟩,⟨w ∘ index n,flat hw n,fun i => hm _⟩,
    fun r hr => ?_,fun k ε hε => ?_,fun r hr k ε hε => ?_⟩
  · rw [data]
    exact hd _ (box hr n)
  · filter_upwards [(tends n).eventually (he k ε hε)] with i hi r hr
    rw [earlier,data]
    exact hi _ (box hr n)
  · filter_upwards [(pad_cont n).continuousAt.eventually (hc _ (box hr n) k ε hε)]
      with u hu hw
    rw [data,data]
    exact hu (box hw n)

lemma square {f : Controls → ℝ} (hf : SquareBound f b) (n : ℕ) :
    SquareBound (fun r => f (pad n r)) b := by
  intro r hr
  refine ⟨(hf _ (box hr n)).1,fun u hu => ?_⟩
  simp only [pad_move]
  exact (hf _ (box hr n)).2 _ (box hu n)

lemma jet {f : Controls → Field N} (hf : SquareJet d f k b) (n : ℕ) :
    SquareJet d (fun r => f (pad n r)) k b := by
  intro r hr
  obtain ⟨he,hh,hv⟩ := hf _ (box hr n)
  refine ⟨he,hh,fun u hu => ?_⟩
  simp only [pad_move]
  exact hv _ (box hu n)

lemma errors (hf : FrozenError p d A₀) (n : ℕ) :
    FrozenError (cut p n) d (lift A₀ n) := by
  constructor
  · intro i r hr h ht
    rw [data,reference,earlier,delta]
    exact hf.1 _ _ (box hr n) _ ht
  intro k l
  obtain ⟨C,hC,hb⟩ := hf.2 k l
  refine ⟨C,hC,?_⟩
  filter_upwards [(tends n).eventually hb] with i hi h ht
  simp only [earlier,order,H_eq,lift,delta,next]
  exact ⟨jet (hi _ ht).1 n,jet (hi _ ht).2 n⟩


end Corner.Tail
