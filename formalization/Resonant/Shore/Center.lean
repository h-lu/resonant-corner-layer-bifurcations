module
public import Resonant.Shore.Slice

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


variable {D F : Set (E N)} {W H : Coeff N} {U : Collar e} {v : Normal}

lemma Twin.shifted (h : Twin d e y)
    (hw : Tube v d D T W) (hh : Tube v e F U H) (s : ℝ)
    (hi : ∀ i, Identical y (fun z => W i z s) (fun z => H i z s)) (i : ℕ) :
    Identical (y,0) (fun z => moving T W i z s) (fun z => moving U H i z s) := by
  have hc (j) : Identical (y,0) (fun z => via T (W j) z s) (fun z => via U (H j) z s) := by
    refine Identical.comp (H := fun z => W j z s) (J := fun z => H j z s) ?_ (h.rays T U)
    rw [U.X_base h.right h.snd]
    exact hi j
  induction i with
  | zero => exact hc 0
  | succ i ih =>
    let B := RefBuild.chart T ∩ RefBuild.chart U
    have hb : IsOpen B := (chart_open T).inter (chart_open U)
    have hs : radialStar B := fun _ hx => ⟨chart_star T ⟨hx.1.1,hx.2⟩,chart_star U ⟨hx.1.2,hx.2⟩⟩
    have hy : (y,(0:ℝ)) ∈ B :=
      ⟨chart_point h.left T h.fst,chart_point h.right U h.snd⟩
    have hu := ih.peeled ((hw.moving h.left i).reg.restrict inter_subset_left)
      ((hh.moving h.right i).reg.restrict inter_subset_right) hb hs hy
    exact ((hc (i+1)).pair hu).post (H := fun z : ℝ × ℝ => z.1 + s*z.2)
      (contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd))

lemma Twin.center (h : Twin d e y)
    (hw : Tube v d D T W) (hh : Tube v e F U H)
    (hi : ∀ i s, Identical y (fun z => W i z s) (fun z => H i z s)) (i : ℕ) (s : ℝ) :
    central T W i y s = central U H i y s :=
  (h.shifted hw hh s (fun j => hi j s) i).value


end Corner.Shore
