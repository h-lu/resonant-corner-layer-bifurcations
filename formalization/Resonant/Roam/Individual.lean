module
public import Resonant.Bend.Composite

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {D : Set (E N)}


lemma individual_smooth (P : Product M v) (hd : d ∈ M.P.S) (hD : Label d D) :
    SmoothN d (P.U d D) := by
  filter_upwards [P.common] with h hh
  exact (hh _ hd _ hD).1

lemma individual_flat (P : Product M v) (hd : d ∈ M.P.S) (hD : Label d D) :
    ResidualFlat d (P.U d D) := by
  have hu := Plumb.residual P
  intro i
  constructor
  · obtain ⟨_,_,hb⟩ := hu i 0 1 one_pos
    filter_upwards [hb] with h hh _
    exact ⟨fun x hx => (hh _ hd _ hD x hx).1 x hx,fun _ _ => contDiffAt_const⟩
  intro j K hK
  obtain ⟨C,hC,hb⟩ := hu i j K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh _ x hx
  rw [Pi.zero_apply,sub_zero]
  exact (hh _ hd _ hD x hx).2.1

lemma individual_weights (P : Product M v) (hv : Calibrated v)
    (hd : d ∈ M.P.S) (hD : Label d D) : Weights d (P.U d D) := by
  obtain ⟨c,hc,C,hC,hb⟩ := Plumb.weights P hv
  refine ⟨c,hc,2*C,by positivity,?_⟩
  filter_upwards [hb] with h hh x hx
  obtain ⟨hl,hu⟩ := hh _ hd _ hD x hx
  refine ⟨(sub_le_sub_left (by linarith : C ≤ 2*C) _).trans hl,?_⟩
  have h₀ := (hu 0 (by decide)).1
  have h₁ := (hu 1 le_rfl).1
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at h₀
  exact (add_le_add h₀ h₁).trans_eq (by ring)

lemma individual_expansion (P : Product M v) (hv : Calibrated v)
    (hd : d ∈ M.P.S) (hD : Label d D) : Expansion v d D (P.U d D) (P.W d D) := by
  let a : Site N := ⟨d,M.P.compact.1 _ hd⟩
  have hw := P.R.tube hv a hD
  have he : P.W d D = RefBuild.central a.tube (P.R.layer a D) := jets_site P.R a D
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]; exact fun _ hy => hw.central_lead a.valid hD hy
  · rw [he]; exact fun i _ hy => hw.central_smooth a.valid i hy
  · rw [he]; exact hw.central_bound a.valid
  intro l i j k
  obtain ⟨C,hC,hb⟩ := Reading.expansion P hv l i j k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh y hy s hs
  exact (hh _ hd _ hD y hy s hs).2.1


end Corner.Roam
