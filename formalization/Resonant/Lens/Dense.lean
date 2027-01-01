module
public import Resonant.Lens.Residual

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


lemma Probe.dense (p : Probe M) (hx : p.x ∈ off p.d) (L : ℝ) :
    (0:Box N) ∈ closure (p.move L ⁻¹' (Ioi (0:ℝ) ×ˢ univ ×ˢ core p.d)) := by
  let U : Set (Box N) := Ioi (0:ℝ) ×ˢ univ ×ˢ core p.d
  have hc : p.loc ∈ closure U := by
    unfold U
    rw [closure_prod_eq,closure_prod_eq]
    exact ⟨subset_closure p.pos,subset_closure (mem_univ _),off_dense p.c.base.valid hx⟩
  rw [← p.back_loc L]
  refine closure_mono ?_ (mem_closure_image (p.back_reg L).continuousAt hc)
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_preimage,p.inverse L hz.1]
  exact hz

lemma Cost.extend (hf : Cost b L A f) (hg : Cost b L B g)
    (hx : ∀ i, (b i).x ∈ off (b i).d)
    (he : ∀ i, ∀ z : Box N, 0 < z.1 → z.2.2 ∈ core (b i).d →
      (b i).read f z = (b i).read g z) : Cost b L A g := by
  refine ⟨fun i => (b i).pow _,Weighted.smooth hg,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := Weighted.bound hf k
  refine ⟨C,hC,fun i => ?_⟩
  let p := b i
  let U := p.move L ⁻¹' (Ioi (0:ℝ) ×ˢ univ ×ˢ core p.d)
  have ho : IsOpen U := (isOpen_Ioi.prod (isOpen_univ.prod (core_open p.c.base.valid))).preimage
    (p.move_reg L).continuous
  have ha : EqOn (p.view L f) (p.view L g) U := fun z hz => he i _ hz.1 hz.2.2
  have hc := ((Weighted.smooth hf i).continuousAt_iteratedFDeriv
    (by simp : (k:ℕ∞ω) ≤ ∞)).norm.continuousWithinAt (s := U)
  have hd := ((Weighted.smooth hg i).continuousAt_iteratedFDeriv
    (by simp : (k:ℕ∞ω) ≤ ∞)).norm.continuousWithinAt (s := U)
  refine (hd.closure_le (p.dense (hx i) L) hc (fun z hz => ?_)).trans (hb i)
  exact (congrArg norm (((ha.eventuallyEq_of_mem (ho.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds)).ge

end Corner.Lens
