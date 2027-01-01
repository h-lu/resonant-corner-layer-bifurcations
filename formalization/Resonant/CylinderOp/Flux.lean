module
public import Resonant.PacketBounds.Inverse

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}


def matrix (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) : Matrix :=
  Strip.flat S M h p + Strip.delta S M h p

def flux (S : Scale) (M : Cylinder) (h : ℝ) (I : Axis) (f : Wave) : Wave :=
  ∑ J, asWave (fun p => matrix S M h p I J) * part J f

def main (S : Scale) (M : Cylinder) (h : ℝ) (f : Wave) :=
  flux S M h 0 f - dz (flux S M h 1 f) - dx (flux S M h 2 f)

def shifted (S : Scale) (M : Cylinder) (h a : ℝ) (f : Wave) :=
  main S M h f - (a:ℂ) • f

lemma plus (hP : Words.Multiplier P) (hQ : Words.Multiplier Q) :
    Words.Multiplier (P+Q) := by
  refine ⟨hP.1.add hQ.1,fun f hf => ?_⟩
  rw [show asWave (P+Q) = asWave P + asWave Q by funext z x; simp [asWave],add_mul]
  exact add_rapid (hP.2 hf) (hQ.2 hf)

lemma constant (a : ℝ) : Words.Multiplier (fun _ => a) := by
  refine ⟨contDiff_const,fun f hf => ?_⟩
  exact smul_rapid hf (a:ℂ)

lemma times (hP : Words.Multiplier P) (a : ℝ) :
    Words.Multiplier (fun p => P p * a) := by
  refine ⟨hP.1.mul contDiff_const,fun f hf => ?_⟩
  rw [show asWave (fun p => P p*a) * f = (a:ℂ) • (asWave P * f) by
    funext z x; simp [asWave]; ring]
  exact smul_rapid (hP.2 hf) _

lemma mult (hd : Valid M h) (S : Scale) (I J : Axis) :
    Words.Multiplier (fun p => matrix S M h p I J) := by
  have he : Words.Multiplier (linear S) := by
    have hh := times (confining S) 2
    rw [show linear S = fun p => S.L.potential p.1 * 2 by funext p; exact mul_comm ..]
    exact hh
  exact plus (plus (constant _) (times (times he _) _)) (simple (hd.corrected S I J))

lemma flux_rapid (hd : Valid M h) (S : Scale) (I : Axis) (hf : rapidWave f) :
    rapidWave (flux S M h I f) :=
  sum_rapid _ fun J _ => (mult hd S I J).2 (part_rapid J hf)

lemma main_rapid (hd : Valid M h) (S : Scale) (hf : rapidWave f) :
    rapidWave (main S M h f) :=
  sub_rapid (sub_rapid (flux_rapid hd S _ hf) (dz_rapid (flux_rapid hd S _ hf)))
    (dx_rapid (flux_rapid hd S _ hf))

lemma shifted_rapid (hd : Valid M h) (S : Scale) (a : ℝ) (hf : rapidWave f) :
    rapidWave (shifted S M h a f) := sub_rapid (main_rapid hd S hf) (smul_rapid hf _)

def row (V : Matrix) (I : Axis) (u : Triple) := ∑ j, (V I j:ℂ) * u j

lemma read_flux (S : Scale) (M : Cylinder) (h : ℝ) (I : Axis) (f : Wave) (p : Plane) :
    flux S M h I f p.1 p.2 = row (matrix S M h p) I (triple (waveJet f) p) := by
  simp only [flux,Finset.sum_apply,row,Pi.mul_apply,asWave,part,slot_at]

lemma by_rows (V : Matrix) (u w : Triple) :
    polar V u w = sesq (u 0) (row V 0 w) +
      sesq (u 1) (row V 1 w) + sesq (u 2) (row V 2 w) := by
  have he : polar V u w = ∑ i, sesq (u i) (row V i w) := by
    simp only [polar,sesq,row,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..
  rw [he,Fin.sum_univ_three]

end Corner.CylinderOp
