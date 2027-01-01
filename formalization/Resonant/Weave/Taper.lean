module
public import Resonant.Lens.Neumann
public import Resonant.Reference.Partial

@[expose] public noncomputable section
namespace Corner.Weave
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q : Field N} {ι κ X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

open Gauge OuterPath Lens Finset
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {θ : Line} {α : ℕ → ℝ} {Y Z : ℕ → Piece N} {a h : ℝ}


def curtain (θ : Line) (a : ℝ) : Piece N := fun _ _ => taper θ a

lemma lit (hθ : Cut θ 1) (b : ι → Probe M) (a : ι → ℝ) (h : ∀ i, (b i).h ≤ a i) :
    Tame (fun _ : ι => (0:Lens.Box N)) (fun i => (b i).view L (curtain θ (a i))) := by
  have ht : Tame (fun _ : ι => (0:Lens.Box N)) (fun i _ => (b i).h / a i) := by
    refine bounded_const ⟨1,one_pos,fun i => ?_⟩
    have ha := (b i).pos.trans_le (h i)
    rw [Real.norm_of_nonneg (div_pos (b i).pos ha).le]
    exact (div_le_one ha).mpr (h i)
  refine ((ht.mul (at_zero contDiff_fst.exp)).post hθ.2.1).congr fun i => .of_forall fun z => ?_
  change θ ((b i).h*Real.exp z.1 / a i) = θ ((b i).h/a i * Real.exp z.1)
  rw [div_mul_eq_mul_div]

lemma dark (hθ : Cut θ 1) (ha : 0 < a) (p : Probe M) (hh : a < p.h) :
    p.view L (curtain θ a) =ᶠ[𝓝 0] 0 := by
  have ht : ContinuousAt (fun z : Lens.Box N => p.h*Real.exp z.1) 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp continuousAt_fst)
  filter_upwards [ht.eventually (lt_mem_nhds (by simpa using hh :
    a < p.h*Real.exp (0:Lens.Box N).1))] with z hz
  exact cut_off hθ (((one_le_div ha).mpr (le_of_lt hz)).trans (le_abs_self _))

lemma curtain_bound (hθ : Cut θ 1) (b : ι → Probe M) (L : ℝ) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    Tame (fun _ : ι => (0:Lens.Box N)) (fun i => (b i).view L (curtain θ (a i))) := by
  let I := {i // (b i).h ≤ a i}
  have ht := lit (L := L) hθ (fun i : I => b i.val) (fun i => a i.val) fun i => i.property
  have hz := Tame.const (0:ℝ) (fun _ : ι => (0:Lens.Box N))
  refine ⟨fun i => ?_,fun k => ?_⟩
  · rcases le_or_gt (b i).h (a i) with h|h
    · exact ht.smooth ⟨i,h⟩
    exact (hz.smooth i).congr_of_eventuallyEq (dark hθ (ha i) _ h)
  obtain ⟨C,hC,hc⟩ := ht.bound k
  obtain ⟨D,hD,hd⟩ := hz.bound k
  refine ⟨max C D,by positivity,fun i => ?_⟩
  rcases le_or_gt (b i).h (a i) with h|h
  · exact (hc ⟨i,h⟩).trans (le_max_left ..)
  rw [((dark (L := L) hθ (ha i) _ h).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (hd i).trans (le_max_right ..)

lemma gated (hf : Cost b L A f) (hθ : Cut θ 1) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Weighted (fun i => (b i).h^A) (fun _ : ι => (0:Lens.Box N))
      (fun i => (b i).view L (curtain θ (a i) * f)) :=
  ((Weighted.unit (curtain_bound hθ b L a ha)).mul hf).change fun _ => one_mul _

end Corner.Weave
