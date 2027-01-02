module
public import Resonant.Mobile.Cuts
public import Resonant.Mobile.Algebra

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

lemma Tracks.lap {G : ι → Field N} (h : Tracks l X x 2 G g) :
    Tendsto (fun i => Lap (G i) (X i)) l (𝓝 (Lap g x)) := by
  simp only [Flatten.lap_hess]
  exact tendsto_finsetSum _ fun _ _ => ((h.diff.diff.eval _).eval _).value

lemma Tracks.expenses {G : ι → Field N} (h : Tracks l X x 2 G g) (k : ℕ) :
    Tendsto (fun i => expense (G i) k (X i)) l (𝓝 (expense g k x)) := by
  have hc : Tendsto (fun i => cross (G i) (G i) (X i)) l (𝓝 (cross g g x)) := by
    unfold cross
    exact tendsto_finsetSum _ fun j _ =>
      (h.diff.eval (UC.basis j)).value.mul (h.diff.eval (UC.basis j)).value
  exact (hc.const_mul _).sub ((h.value.const_mul _).mul h.lap)

lemma costs (hs : SmoothCompactData S) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ L > 0, ∀ d ∈ S, ∀ x ∈ d.closed, expense (f*d.q) k x ≤ L ∧
      expense (1-f) k x ≤ L := by
  have hf' : ContDiff ℝ 2 (1-f) := ((contDiff_const (c := (1:ℝ))).sub hf).of_le (by simp)
  have h₀ : ∃ L > 0, ∀ d ∈ S, ∀ x ∈ d.closed, expense (f*d.q) k x ≤ L := by
    apply bounded (F := fun d => expense (f*d.q) k) hs
    intro B d P Q X x M _ _ hx hx' ht
    have hu : Tracks atTop (fun i => P i (X i)) x 2 (fun _ => f) f :=
      Tracks.fixed hf.contDiffAt (M.direct (Eventually.of_forall hx) ht 0).value 2
        (Eventually.of_forall fun _ => hf.contDiffAt)
    exact (hu.mul (M.gap (Eventually.of_forall hx) ht hx' 2)).expenses k
  obtain ⟨a,ha,h⟩ := h₀
  obtain ⟨b,hb,h'⟩ := bounded (F := fun _ => expense (1-f) k) hs (fun M _ _ hx _ ht =>
    (expense_cont hf' k).continuousAt.tendsto.comp
      (M.direct (Eventually.of_forall hx) ht 0).value)
  exact ⟨max a b,lt_max_of_lt_left ha,fun _ hd _ hx =>
    ⟨(h _ hd _ hx).trans (le_max_left ..),(h' _ hd _ hx).trans (le_max_right ..)⟩⟩

lemma neutral (hd : Geometry d) (hD : Label d D) (hf : SliceCut d D a b f) :
    Neutral d (f*d.q) ∧ Neutral d (1-f) := by
  have he : ∀ x ∉ strip d D b, f*d.q =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    intro x hx
    filter_upwards [hf.off hx] with y hy
    simp [hy]
  obtain ⟨T⟩ := collar hd
  refine ⟨Neutral.of_const hd hD hf.stop (contDiff_iff_contDiffAt.mpr fun x => ?_) he,
    (hf.weights hd hD T).2⟩
  by_cases hx : x ∈ strip d D b
  · exact (hf.reg.contDiffAt.mul (hd.gap_smooth _ (subset_closure
      (strip_domain hd hD hf.stop hx)))).of_le (by simp)
  exact contDiffAt_const.congr_of_eventuallyEq (he x hx)


end Corner.Mobile
