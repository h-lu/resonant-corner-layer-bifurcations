module
public import Resonant.SeedEstimate.Sample

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def change (U R : Family N) (p : Field N) :=
  Corner.Z ((shell N).mean p) U - Corner.Z (shell N) R

lemma value_eq (W : Coeff N) (j : ℕ) (h : ℝ) (x : E N) :
    finiteSum W j h x = RefBuild.trunc j h (RefBuild.value W x (fast h x)) := by
  simp only [finiteSum,Finset.sum_apply,sample,RefBuild.trunc,RefBuild.value]

lemma expansion (hd : Geometry ((shell N).mean p)) (H : Built v p U)
    (ha : a ≤ 1/5) (j : ℕ) :
    Rate (slab N a) (j+1) (Corner.Z ((shell N).mean p) U - (2:ℝ) • finiteSum H.W j) := by
  obtain ⟨C,hC,he⟩ := RadialApprox.jet hd H j
  refine ⟨_,Major.const hC.le,?_⟩
  filter_upwards [he] with h hh x hx
  have hn := closed_ne hx.1
  have ht := hh _ (direction_mem hn) (rho x) (hx.2.trans ha)
  rw [show 1+rho x = ‖x‖ by unfold rho; ring,radial hn,mul_comm C] at ht
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,value_eq]
  exact ht

lemma finite_diff (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) (j : ℕ) :
    finiteSum B.W j - finiteSum D.W j = finiteSum (delta B D) j := by
  simp only [finiteSum,delta,sample_sub,Finset.sum_sub_distrib]

lemma difference (hN : 2 ≤ N) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R)
    (ha : a ≤ 1/5) (j : ℕ) :
    Rate (slab N a) (j+1)
      (change U R (seed N k I χ) - (2:ℝ) • finiteSum (delta B D) j) := by
  rw [change,← finite_diff,smul_sub,sub_sub_sub_comm]
  exact (expansion (seed_geometry hN hk) B ha j).sub (expansion (geometry hN) D ha j)

lemma angle_local (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (hs : Setup B D O) (ha : a ≤ 1/5) (ht : slab N a ⊆ O) :
    Rate (slab N a) (2*k+2) (remain (change U R (seed N k I χ))) := by
  have he := (difference (by omega) hk B D ha (2*k+1)).remain (by omega)
    (fun _ hx => hx.1) (fun _ hx => slab_pole (by omega) hx)
  rw [remain_sub,remain_smul,finiteSum,remain_sum] at he
  have hf : Rate (slab N a) (2*k+2)
      (∑ i ∈ Finset.range (2*k+1+1), remain (sample i (delta B D i))) :=
    Rate.sum fun i _ => sample_angular (hs.split (by omega) hv hk i) hs.toPatch hN ht
  simpa only [sub_add_cancel] using! he.add (hf.const_mul 2)

end Corner.SeedEstimate
