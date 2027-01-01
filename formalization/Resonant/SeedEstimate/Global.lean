module
public import Resonant.SeedEstimate.Jet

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

lemma weight_bound (hw : Weights ((shell N).mean p) U) :
    Rate (shell N).closed 0 (Corner.Z ((shell N).mean p) U) := by
  obtain ⟨c,_,C,hC,hb⟩ := hw
  refine ⟨_,(Major.const hC.le).mul ((Major.const zero_le_one).add Major.coord),?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with h hh hp x hx
  have ht := (hh x hx).2
  rw [pow_zero,one_mul,fast,abs_div,abs_of_pos hp]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ht

lemma basic (hN : 2 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    Rate (shell N).closed 0 (change U R (seed N k I χ)) :=
  (weight_bound (B.reference hv (seed_geometry hN hk)).2.2.1).sub
    (weight_bound (D.reference hv (geometry hN)).2.2.1)

theorem angle (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    Rate (shell N).closed (2*k+2) (remain (change U R (seed N k I χ))) := by
  obtain ⟨a,ha,ha',hs⟩ := setup hk.2.2.2 B D
  have he := angle_local hN hv hk hs ((half_lt_self ha).le.trans ha') (small_slab ha)
  exact he.extend ((basic (by omega) hv hk B D).remain (by omega) Subset.rfl
    (fun _ hx => to_pole (by omega) hx)) (half_pos ha)

lemma order_local (hN : 2 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (hs : Setup B D O) (ha : a ≤ 1/5) (ht : slab N a ⊆ O) :
    Rate (slab N a) (k+1) (change U R (seed N k I χ)) := by
  have he := difference hN hk B D ha k
  have hf : Rate (slab N a) (k+1) (finiteSum (delta B D) k) := by
    apply Rate.sum
    intro i _
    exact (sample_rate (hs.order hN hv hk i) (compact hN a) ht i).weaken (by omega)
  simpa only [sub_add_cancel] using he.add (hf.const_mul 2)

theorem order (hN : 2 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    Rate (shell N).closed (k+1) (change U R (seed N k I χ)) := by
  obtain ⟨a,ha,ha',hs⟩ := setup hk.2.2.2 B D
  have he := order_local hN hv hk hs ((half_lt_self ha).le.trans ha') (small_slab ha)
  exact he.extend (basic hN hv hk B D) (half_pos ha)

end Corner.SeedEstimate
