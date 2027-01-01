module
public import Resonant.FibreInverse.Separation
public import Resonant.Folds.Chart

@[expose] public noncomputable section
namespace Corner.FibreInverse
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)


namespace DataAt

variable (D : DataAt G β u T)

def source (β : Weight B) (h c : ℝ) (u : X B) (T : Frame B n) : Op B :=
  ContinuousLinearMap.mul ℝ (X B) (Folds.V (h^3) u) -
    h • ((ContinuousLinearMap.mul ℝ (X B) β.density).comp (T.comp (dual β c T)))

lemma source_apply (β : Weight B) (h c : ℝ) (u : X B) (T : Frame B n) (w : X B) :
    source β h c u T w = Folds.V (h^3) u * w - h • (β.density * T (dual β c T w)) := rfl

include D in
lemma maps (h c : ℝ) (w : G.fixed) : Folds.S B (source β h c u T w) ∈ G.fixed :=
  G.apply_S (G.fixed.sub_mem (G.mul (G.applied _ D.base) w.2)
    (G.fixed.smul_mem h (G.mul (G.den D.weight) (D.range _))))

def compactPart (D : DataAt G β u T) (h c : ℝ) : G.fixed →L[ℝ] G.fixed :=
  ((Folds.S B).comp ((source β h c u T).comp G.fixed.subtypeL)).codRestrict G.fixed (D.maps h c)

lemma compact (D : DataAt G β u T) (h c : ℝ) : IsCompactOperator (D.compactPart h c) :=
  ((S_compact B).comp_clm ((source β h c u T).comp G.fixed.subtypeL)).codRestrict
    (D.maps h c) G.closed

def lhs (D : DataAt G β u T) (h c : ℝ) : G.fixed →L[ℝ] G.fixed :=
  h^3 • ContinuousLinearMap.id ℝ G.fixed - D.compactPart h c

def rhs (D : DataAt G β u T) (h : ℝ) : G.fixed →L[ℝ] G.fixed :=
  (h • (Folds.S B).comp ((ContinuousLinearMap.mul ℝ (X B) β.density).comp G.fixed.subtypeL)).codRestrict
    G.fixed (fun p => G.fixed.smul_mem _ (G.apply_S (G.mul (G.den D.weight) p.2)))

lemma iff_eq (D : DataAt G β u T) (h c : ℝ) (w p : G.fixed) :
    Penal β h c u T w p ↔ D.lhs h c w = D.rhs h p := by
  rw [Penal,Acts,L_apply,mul_sub,map_sub,smul_sub,← Subtype.coe_inj]
  change _ ↔ h^3 • (w : X B) - Folds.S B (source β h c u T w) = h • Folds.S B (β.density * p)
  rw [source_apply,map_sub,map_smul]
  rw [sub_sub_eq_add_sub,eq_sub_iff_add_eq,sub_add_eq_add_sub]

lemma invertible (D : DataAt G β u T) (hh : 0 < h) (hi : ∀ w ∈ G.fixed,
    Penal β h c u T w 0 → w = 0) : (D.lhs h c).IsInvertible := by
  refine Folds.fredholm0 (A := ↥G.fixed) (T := D.lhs h c) (pow_pos hh 3) ?_ ?_
  · have he : (fun w => D.lhs h c w - h ^ 3 • w) = fun w => -(D.compactPart h c w) := by
      funext w
      change h^3 • w - _ - _ = _
      abel
    rw [he]
    exact (D.compact h c).neg
  intro w hw
  apply Subtype.ext
  exact hi w w.2 ((D.iff_eq h c w 0).2 (by rw [hw,map_zero]))

end DataAt

end Corner.FibreInverse
