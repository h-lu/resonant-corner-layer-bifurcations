module
public import Resonant.Locality.Pairing

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma Wave.mass (M : Wave R v B D U F S a α Y) (hf : SliceCut B.d D b c f)
    (hs : tsupport f ⊆ B'.d.Ω) :
    Cost R true (fun i => 1 - ‖emb B' (sample B' (f*Y i))‖^2) := by
  have he := M.loss hf
  have hm := (M.reg.mul (f := f) fun _ _ => hf.reg.contDiffAt).2 0
  have h := (Isolate.pair_left he M.cost).add (Isolate.pair_right hm.value he)
  refine h.congr ?_
  filter_upwards [M.event] with i hi
  have hu := classical_cont hi.2.1
  have hh := moved_cont (hf.support M.site.label) hf.reg.continuous hu B.ok.isOpen
  rw [← pair_self,mass_eq (hf.support M.site.label) hs hh,sample_loss B hf.reg.continuous hu,
    map_sub,sub_apply,map_sub,sample_unit B hi.2]
  ring

structure Quasi (B' : Base N) (h : ℝ) (G : Family N) (b : ℝ) (u : Field N) (δ : ℝ) : Prop where
  regular : ClassicalField B'.d (G h)
  field : ClassicalField B'.d u
  mass : |1 - ‖emb B' (sample B' u)‖^2| ≤ δ
  error : ‖emb B' (sample B' (defect B'.d G h b u))‖ ≤ δ

lemma Quasi.action (q : Quasi B' h G b u c) (A : Resolution B' h (G h)) :
    Acts h A.base (sample B' u) (b • sample B' u + sample B' (defect B'.d G h b u)) := by
  have hu := read_sample B' (classical_cont q.field)
  have he := read_sample B' (defect_cont B' q.regular q.field b)
  refine Acts.of_classical A.pos q.field A.base_eq hu ?_
  intro x hx
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,← hu x,← he x,defect,Pi.sub_apply,
    Pi.smul_apply,add_sub_cancel]

namespace Bridge
variable (L : Bridge v B B' D U V F G S a) (M : Wave R v B D U F S a α Y)
include L M

lemma quasi (hf : SliceCut B.d D b c f) (hs : tsupport f ⊆ B'.d.Ω) (K : ℝ) :
    ∀ᶠ i in R.l, Quasi B' (R.h i) G (α i) (f*Y i) (R.h i^K) := by
  filter_upwards [L.right.regular M.along,M.reg.int,M.mass hf hs K,
    (L.residual M hf hs).clm (emb B') K] with i hi h₁ h₂ h₃
  exact ⟨hi.1,(transfer_classical B' hf.reg (hf.support L.left.label) hs h₁).2,h₂,h₃⟩

end Bridge


def Transport (B B' : Base N) (F G : Family N) (a : ℝ) (f : Field N) (h δ : ℝ) :=
  ∀ b ≤ a, ∀ φ, Mode B.d h (F h) b φ → Quasi B' h G b (f*φ) δ

lemma Bridge.transport (L : Bridge v B B' D U V F G S a) (hS : Along R S)
    (hf : SliceCut B.d D b c f) (hs : tsupport f ⊆ B'.d.Ω) (K : ℝ) :
    ∀ᶠ i in R.l, Transport B B' F G a f (R.h i) (R.h i^K) := by
  let A := fun i => {p : ℝ × Field N | p.1 ≤ a ∧ Mode B.d (R.h i) (F (R.h i)) p.1 p.2}
  have M : Wave (RankOne.across R A) v B D U F S a (fun p => p.2.1) (fun p => p.2.2) :=
    ⟨L.left,hS.across A,RankOne.over_iff.mpr (Eventually.of_forall fun _ _ h => h)⟩
  filter_upwards [RankOne.over_iff.mp (L.quasi M hf hs K)] with i hi k hk ψ hψ
  exact hi (k,ψ) ⟨hk,hψ⟩

end Corner.Locality
