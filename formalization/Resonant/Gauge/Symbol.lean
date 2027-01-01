module
public import Resonant.Gauge.Weight

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


def br (m : ℤ) (s : ℝ) := (1+|s|)^m

lemma br_pos (m : ℤ) (s : ℝ) : 0 < br m s := by unfold br; positivity

lemma br_mono (h : m ≤ l) (s : ℝ) : br m s ≤ br l s :=
  zpow_le_zpow_right₀ (by simp) h

def regular (V : X → Line) (x : X) :=
  ∀ s, ContDiffAt ℝ ∞ (Function.uncurry V) (x,s)

lemma regular.reg (h : regular V x) : Reg {x} V := by
  rintro _ rfl
  exact h

/-- Two-sided symbol bounds for the collection of all sampled slow variables. -/
structure Growth (a : ι → X) (m : ℤ) (W : ι → X → Line) : Prop where
  smooth : ∀ i, regular (W i) (a i)
  bound : ∀ k j : ℕ, ∃ C > 0, ∀ i, ∀ s : ℝ,
    ‖iteratedFDeriv ℝ j (fun y => rd (W i) k y s) (a i)‖ ≤ C * br (m-k) s

namespace Growth
lemma fixed [CompleteSpace X] (h : Both O m V) (hk : K ⊆ O) (hc : IsCompact K)
    (ha : ∀ i, a i ∈ K) : Growth a m (fun _ => V) := by
  refine ⟨fun i => h.reg _ (hk (ha i)),fun k j => ?_⟩
  obtain ⟨C,hC,hb⟩ := bound_jets (h.line k).bound hk hc j
  exact ⟨C,hC,fun i => hb _ (ha i)⟩

lemma reindex (h : Growth a m W) (σ : κ → ι) :
    Growth (a ∘ σ) m (W ∘ σ) := by
  refine ⟨fun i => h.smooth _,fun k j => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound k j
  exact ⟨C,hC,fun i => hb _⟩

lemma weight (h : Growth a m W) (k : ℕ) (s : ι → ℝ) :
    Weighted (fun i => br (m-k) (s i)) a (fun i y => rd (W i) k y (s i)) := by
  refine ⟨fun _ => br_pos ..,fun i => ((h.smooth i).reg.line k).at_s rfl _,fun j => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound k j
  exact ⟨C,hC,fun i => hb i _⟩

lemma of_weight (hs : ∀ i, regular (W i) (a i))
    (hw : ∀ k : ℕ, Weighted (fun i : ι × ℝ => br (m-k) i.2)
      (fun i => a i.1) (fun i y => rd (W i.1) k y i.2)) : Growth a m W := by
  refine ⟨hs,fun k j => ?_⟩
  obtain ⟨C,hC,hb⟩ := (hw k).bound j
  exact ⟨C,hC,fun i s => hb (i,s)⟩

lemma congr (h : Growth a m W) (he : ∀ i, H i =ᶠ[𝓝 (a i)] W i) :
    Growth a m H := by
  refine ⟨fun i s => (h.smooth i s).congr_of_eventuallyEq ?_,fun k j => ?_⟩
  · filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (a i,s)).eventually (he i)]
      with z hz
    exact congrFun hz _
  obtain ⟨C,hC,hb⟩ := h.bound k j
  refine ⟨C,hC,fun i s => ?_⟩
  have hh : (fun y => rd (H i) k y s) =ᶠ[𝓝 (a i)] fun y => rd (W i) k y s :=
    (he i).mono fun _ ht => congrArg (fun f => iteratedDeriv k f s) ht
  rw [(hh.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb i s

lemma mono (h : Growth a m W) (hm : m ≤ l) : Growth a l W := by
  refine ⟨h.smooth,fun k j => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound k j
  exact ⟨C,hC,fun i s => (hb i s).trans (mul_le_mul_of_nonneg_left
    (br_mono (by omega) _) hC.le)⟩

lemma comp {V : ι → Y → Line} (h : Growth (fun i => F i (a i)) m V) (hf : Tame a F) :
    Growth a m (fun i => V i ∘ F i) := by
  refine of_weight (fun i s => (h.smooth i s).comp
    (f := fun z : X × ℝ => (F i z.1,z.2)) (a i,s)
    (((hf.smooth i).comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)) ?_
  intro k
  exact ((h.reindex (Prod.fst (β := ℝ))).weight k Prod.snd).comp
    (F := F ∘ Prod.fst) (a := a ∘ Prod.fst) (hf.reindex Prod.fst)

end Growth


end Corner.Gauge
