module
public import Resonant.SpinForm.Stable

@[expose] public noncomputable section
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

lemma compare {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Plane → Z} (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h) (ha : 0 < A)
    (he : ∀ y ∈ band h, PoleSource.Control F (x,y) A) :
    Pair (F (x,h)) (F (x,t)) (lag h t) (2*A) := by
  have hl : A ≤ 2*A := by linarith
  refine ⟨(he _ (inside h)).val.trans hl,(he _ ht).val.trans hl,?_⟩
  exact SpinForm.change (f := fun y => F (x,y)) hh ht ha.le (fun y hy => (he y hy).slope true)

lemma coefficient (hx : x ∈ interior G.K) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ ({x} : Set ℝ), ∀ z w, PoleSource.Control (PoleSource.coeff G z w) (ρ,h) C := by
  have hd : ShapeSlide.Domain P.I {x} :=
    ⟨G.family.1,isCompact_singleton,singleton_subset_iff.mpr (G.inside (interior_subset hx))⟩
  obtain ⟨A,hA,ha⟩ := profile_bound hd G.family
  obtain ⟨B,hB,hb⟩ := gate_bound (ShapeAngle.frame G.family (hd.inside (mem_singleton x))) rfl
  refine ⟨((1+B)*A + (1+B)*A) + (B*A+B*A),by positivity,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin,Strip.log_pos] with h he hf hh hl ρ hr z w
  have hz : Strip.InBand h (0,w) := by simp only [Strip.InBand,abs_zero]; positivity
  have hi (u : ℝ) (hu : Strip.InBand h (u,w)) :
      PoleSource.Control (PoleSource.coeff G u w) (ρ,h) (((1+B)*A + (1+B)*A) + (B*A+B*A)) := by
    rw [formula]
    have hg := hf ρ u hu
    exact (hg.one_sub.mul (he ρ hr _ hz)).add (hg.mul (he ρ hr _ hu))
  by_cases hu : Strip.InBand h (z,w)
  · exact hi z hu
  apply (hi 0 hz).congr
  rw [at_zero,formula]
  filter_upwards [gate_off hh hl (lt_of_not_ge hu) ρ] with q hq
  simp [hq]

lemma multiplier_pair (hx : x ∈ interior G.K) (E : Anchor R L N D W) :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ z w,
      Pair (multiplier (G.Y x) (R.h i) z w) (multiplier (G.Y x) (W i) z w) (lag (R.h i) (W i)) A := by
  obtain ⟨C,hC,hb⟩ := coefficient hx
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [across (R := R) hb,E.local_mem,
    R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with i hi ht hh z w
  exact compare (F := PoleSource.coeff G z w) (x := x) hh ht hC (fun y hy => hi y hy x (mem_singleton x) z w)

end Corner.SpinSource
