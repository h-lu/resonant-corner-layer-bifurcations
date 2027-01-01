module
public import Resonant.PulseSheet.Read

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}
namespace Patch
variable (s : Patch A U χ H L T p β ξ)
include s

lemma unique (ht : |t| < H^p) (hx : |x| ≤ H^β) (hy : |y| ≤ H^β)
    (he : Same A.d (sheet U χ H ξ t x) (sheet U χ H ξ t y)) :
    y = x := by
  rw [← (s.read ht hy).2,← pairing_of_same (B := A) he]
  exact (s.read ht hx).2

theorem embeds (hr : r < H^p) :
    Embeds A.d (rootSet χ.m r) (sheet U χ H ξ) := by
  let S := {z : ℝ × ℝ | |z.1| < H^p ∧ |z.2| < H^β}
  have ha : IsOpen S := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨S,ha,fun z hz => ?_,χ.ψ,readout A U χ H,?_⟩
  · exact ⟨hz.1.trans_lt hr,s.root _ (hz.1.trans hr.le) _ hz.2⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  exact ⟨fun z hz => ⟨s.lift_smooth ht.le hy.le hz,(s.slice _ ht.le).frame.2.1 z hz⟩,
    s.read ht hy.le,fun _ hh he => s.unique ht hy.le hh.2.le he⟩

lemma root_x (ht : |t| ≤ H^p) (hy : y^2 = -χ.m t) :
    |ξ t y| < H^T ∧ χ.Y t (ξ t y) = y ∧ χ.G t (ξ t y) = 0 := by
  obtain ⟨hx,he,_⟩ := s.inverse t ht y (s.root t ht y hy).le
  have hs := s.slice _ ht
  have h := (hs.graph hx.le).2.2.2.2.2.2.2.2.2.1
  rw [he,hy,add_neg_cancel] at h
  exact ⟨hx,he,(mul_eq_zero.mp h).resolve_left hs.frame.2.2.2.2.ne'⟩

lemma coord_x (ht : |t| ≤ H^p) (hx : |x| ≤ H^T) :
    ContDiffAt ℝ ∞ (χ.Y t) x ∧ 0 < deriv (χ.Y t) x := by
  obtain ⟨_,_,_,_,_,_,_,hr,hpos,_⟩ := (s.slice _ ht).graph hx
  exact ⟨hr.comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id),hpos⟩

lemma coord_t (ht : |t| ≤ H^p) (hx : |x| ≤ H^T) :
    ContDiffAt ℝ ∞ (fun u => χ.Y u x) t :=
  ((s.slice _ ht).graph hx).2.2.2.2.2.2.2.1.comp (f := fun u => (u,x)) t
    (contDiffAt_id.prodMk contDiffAt_const)

end Patch


end Corner.PulseSheet
