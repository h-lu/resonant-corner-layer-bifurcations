module
public import Resonant.AngularMass.Polarize

@[expose] public noncomputable section
namespace Corner.AngularMass
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}
open PacketLift
variable {ν : Normal} {j : Fin l}
open Azimuthal
open PacketMass (μ Total point)
variable {r : ℝ} {d₁ d₂ : ℝ × ℝ} {k : ℕ}

lemma finite (V W : Fin l → Slot → ℝ) (J : Finset ℤ) :
    packetPair (truncate J V) (truncate J W) =
      ∑ j, ∑ m ∈ J, (bracket (series (V j) m) (series (W j) m)).re := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_eq_sum (s := J) (fun m hm => by simp [truncate,hm,bracket,cylInt]),Complex.re_sum]
  exact Finset.sum_congr rfl fun m hm => by simp only [truncate,hm,↓reduceIte]

lemma limit (hv : ∀ j, Waveform (𝓜 j) h (V j)) (hw : ∀ j, Waveform (𝓜 j) h (W j)) :
    Tendsto (fun J => packetPair (truncate J V) (truncate J W)) atTop
      (𝓝 (ChartMeasure.mass V W)) := by
  simp_rw [finite,ChartMeasure.mass]
  exact tendsto_finsetSum _ fun j _ => pairing (hv j) (hw j)

lemma paired (hv : ∀ j, Waveform (𝓜 j) h (V j)) (hw : ∀ j, Waveform (𝓜 j) h (W j)) :
    Tendsto (fun J => packetPair (truncate (both J) V) (truncate (both J) W)) atTop
      (𝓝 (ChartMeasure.mass V W)) := (limit hv hw).comp Azimuthal.tends

lemma close (hv : ∀ j, Waveform (𝓜 j) h (V j)) (hw : ∀ j, Waveform (𝓜 j) h (W j))
    (hr : 0 < r) :
    ∀ᶠ J in atTop, ‖packetPair (truncate (both J) V) (truncate (both J) W) -
      ChartMeasure.mass V W‖ ≤ r := by
  exact ((paired hv hw).eventually (Metric.ball_mem_nhds _ hr)).mono fun _ hi =>
    (show dist _ _ < r from hi).le.trans' (dist_eq_norm _ _).ge

theorem common {A D : Fin k → Fin l → Slot → ℝ}
    (ha : ∀ i j, Waveform (𝓜 j) h (A i j)) (hd : ∀ i j, Waveform (𝓜 j) h (D i j))
    (hr : 0 < r) :
    ∃ J, (∀ i s, ‖packetPair (truncate (both J) (A i)) (truncate (both J) (A s)) -
      ChartMeasure.mass (A i) (A s)‖ ≤ r) ∧
      ∀ i, ‖packetPair (truncate (both J) (D i)) (truncate (both J) (D i)) -
        ChartMeasure.mass (D i) (D i)‖ ≤ r :=
  ((eventually_all.mpr fun i => eventually_all.mpr fun s => close (ha i) (ha s) hr).and
    (eventually_all.mpr fun i => close (hd i) (hd i) hr)).exists

end Corner.AngularMass
