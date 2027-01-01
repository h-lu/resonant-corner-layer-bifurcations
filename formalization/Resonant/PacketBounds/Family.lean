module
public import Resonant.PacketBounds.Summation

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}


structure Tame (R : Regime ι) (M : Fin r → Cylinder) (U : ι → Packet r) : Prop where
  real : ∀ᶠ i in R.l, RealPacket M (U i)
  bound : ∃ C ≥ 0, ∀ᶠ i in R.l, Bounded (R.h i) C (U i)
  localize : ∀ j, Local (degrees R) (fun p => U p.1 j p.2)

lemma Tame.zero (R : Regime ι) (M : Fin r → Cylinder) : Tame R M (fun _ => 0) :=
  ⟨Eventually.of_forall fun _ => Packets.zero M,
    ⟨0,le_rfl,Eventually.of_forall fun _ => Bounded.zero _ _⟩,fun _ => Local.zero _⟩

lemma Tame.combine (he : ∀ j, Tame R M (fun i => E₀ i j))
    (hx : ∀ j, Cost R false (fun i => X i j)) :
    Tame R M (fun i => packetSum (E₀ i) (X i)) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · have hh := eventually_all.mpr (fun j => (he j).real)
    exact hh.mono fun _ hi => Packets.combination hi _
  · choose C hc hd using fun j => (he j).bound
    refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hc j,?_⟩
    filter_upwards [eventually_all.mpr hd] with i hi
    exact Bounded.combination (fun j => (hi j).mono
      (Finset.single_le_sum (fun d _ => hc d) (Finset.mem_univ j))) _
  simp only [packetSum,Finset.sum_apply,Pi.smul_apply,← Complex.coe_smul]
  exact Local.sum Finset.univ (fun d _ => ((he d).localize j).mul
    (RankOne.pull (σ := Prod.fst) ((hx d).clm Complex.ofRealCLM) (first R) (fun _ => rfl)))

lemma Tame.sub (hu : Tame R M U) (hw : Tame R M W) : Tame R M (fun i => U i - W i) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  obtain ⟨c,hc,ha⟩ := hw.bound
  refine ⟨(hu.real.and hw.real).mono (fun _ hi => Packets.sub hi.1 hi.2),
    ⟨max C c,hC.trans (le_max_left ..),?_⟩,fun j => (hu.localize j).sub (hw.localize j)⟩
  filter_upwards [hb,ha] with i hi hj
  exact (hi.mono (le_max_left ..)).sub (hj.mono (le_max_right ..))

lemma pair_eq (hw : RealPacket M w) (hh : 0 < h)
    (hb : Bounded h C u) (j : Fin r) :
    (∑' m, bracket (u j m) (w j m)).re =
      ∑ m ∈ frequencies h C, (bracket (u j m) (w j m)).re := by
  rw [tsum_eq_sum (s := frequencies h C) (fun m hm => ?_),Complex.re_sum]
  rw [hb.off hh j hm,← Quartic.bracket_conj (rapid hw j m) zero_rapid,Quartic.bracket_zero
    (rapid hw j m),map_zero]

lemma Tame.mass (hu : Tame R M U) : Cost R false (fun i => packetPair (U i) (U i)) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  unfold packetPair
  apply Cluster.sum_cost
  intro j
  obtain ⟨K,hk,he⟩ := uniform_growth (hu.localize j).toJets.base
  apply Cost.of_le (R := R) (b := false) ((count R hC).mul (hk.mul hk R.scale) R.scale)
  filter_upwards [R.pos,hu.real,hb,he] with i hi hj ht hk'
  rw [pair_eq hj hi ht]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun m _ =>
    (show ‖(bracket (U i j m) (U i j m)).re‖ ≤ _ from by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans ((Quartic.norm_bound
        (rapid hj j m) (rapid hj j m)).trans (mul_self_le_mul_self
          (Quartic.wave_nonneg _) (hk' m))))

lemma Tame.pair (hu : Tame R M U) (hw : Tame R M W) (S : Scale) :
    Cost R false (fun i => packetPair (U i) (W i)) := by
  apply Cost.of_le (hu.mass.add hw.mass)
  filter_upwards [hu.real,hw.real] with i hi hj
  rw [Real.norm_eq_abs]
  exact (PacketGap.cross S hi hj).trans (Real.le_norm_self _)

end Corner.PacketBounds
