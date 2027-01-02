module
public import Resonant.FibreGradient.Forms
public import Resonant.RadialJet.Scalar

@[expose] public noncomputable section
namespace Corner.FibreGradient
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
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}
open FibreEnergy
open BallZero (Fourth)


def potential (G : Symmetries B) (D : Solver G) (β : Weight B) (c : ℝ) (T : Frame B n) :=
  fun x => fourth G D β c (T x)

def gradient3 (G : Symmetries B) (D : Solver G) (β : Weight B) (c : ℝ)
    (T : Frame B n) (x : E n) :=
  (-2:ℝ) • dual β c T (mixed β (T x) (solve G D (FibreEnergy.source β (T x))))

lemma homogeneous {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q V : E n →L[ℝ] E n →L[ℝ] Y) (P : Y →L[ℝ] Y →L[ℝ] ℝ) (c : ℝ) :
    Fourth (fun x => -(c * P (Q x x) (V x x)) / 2) := by
  refine ⟨?_,fun s x => ?_⟩
  · have hq := Q.contDiff (n := ∞) |>.clm_apply contDiff_id
    have hv := V.contDiff (n := ∞) |>.clm_apply contDiff_id
    have hd := (P.contDiff.comp hq).clm_apply hv
    exact ((contDiff_const.mul hd).neg).div_const _
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

lemma quartic (H : FibreInverse.DataAt G β u T) (D : Solver G) (c : ℝ) :
    Fourth (potential G D β c T) := by
  obtain ⟨Q,V,hQ,hV⟩ := forms H D
  have hp : potential G D β c T = fun x => -(c * β.mass (Q x x) (V x x)) / 2 := by
    funext x
    rw [potential,fourth,hQ,hV,diagonal]
  rw [hp]
  exact homogeneous Q V β.mass c

lemma along {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : E n →L[ℝ] E n →L[ℝ] Y) (x y : E n) :
    HasDerivAt (fun s : ℝ => Q (x + s • y) (x + s • y)) (Q y x + Q x y) 0 := by
  have ha : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hb := (Q.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply ha
  simpa only [Function.comp_def,zero_smul,add_zero,add_comm] using hb

lemma along_pair {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ → Y} {f' g' : Y}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (P : Y →L[ℝ] Y →L[ℝ] ℝ) :
    HasDerivAt (fun s => P (f s) (g s))
      (P f' (g 0) + P (f 0) g') 0 := by
  simpa only [Function.comp_def,add_comm] using
    ((P.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg)

end Corner.FibreGradient
