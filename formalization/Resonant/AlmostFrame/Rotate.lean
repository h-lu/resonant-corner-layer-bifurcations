module
public import Resonant.AlmostFrame.Ortho

@[expose] public noncomputable section
namespace Corner.AlmostFrame
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Away JetEnergy
variable {ι : Type} {R : Regime ι} {k n m : ℕ} {b : Bool} {c d : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {x y u v : ι → Y} {w : ι → Fin k → Y}

open Packets Meridian

variable {r : ℕ} {ν : Normal} {M : Fin r → Cylinder} {h : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {D : Fin k → E k}

lemma dot (x y : E k) : ⟪x,y⟫ = ∑ j, x j * y j := by
  simp [PiLp.inner_apply,mul_comm]

lemma rows (hd : Orthonormal ℝ D) (i j : Fin k) :
    (∑ l, D i l * D j l) = if i = j then 1 else 0 := by
  rw [← dot,orthonormal_iff_ite.mp hd]

lemma reconstruct (hd : Orthonormal ℝ D) (x : E k) : ∑ j, ⟪D j,x⟫ • D j = x := by
  let y := ∑ j, ⟪D j,x⟫ • D j - x
  have hh (i : Fin k) : ⟪D i,y⟫ = 0 := by
    dsimp only [y]
    rw [inner_sub_right,hd.inner_right_fintype,sub_self]
  apply sub_eq_zero.mp
  ext j
  exact rows_total (rows hd) (fun j => y j) (fun i => (dot _ _).symm.trans (hh i)) j

lemma rotated (S : Scale) (hF : MFrame ν M h A e) (hd : Orthonormal ℝ D) :
    MFrame ν M h A (fun j => packetSum e (D j)) := by
  have hr := hF.2.1
  refine ⟨hF.1,fun j => combination hr _,fun j l => ?_,?_⟩
  · rw [pair_coord hF _ _ S,rows hd]
  intro l hl u hu
  obtain ⟨x,rfl⟩ := hF.2.2.2 _ hl _ hu
  refine ⟨WithLp.toLp 2 (fun j => ⟪D j,x⟫),?_⟩
  have hx := congrArg (PacketMaps.frame hr) (reconstruct hd x)
  simp only [map_sum,map_smul] at hx
  have hy := congrArg ((PacketMaps.space M).subtype) hx
  rw [map_sum] at hy
  exact hy

lemma components {v w : ι → E k} (h : Approx R v w) (j : Fin k) :
    Approx R (fun i => v i j) (fun i => w i j) := by
  refine ⟨h.right.clm (EuclideanSpace.proj j),?_⟩
  exact h.diff.clm (EuclideanSpace.proj j)

end Corner.AlmostFrame
