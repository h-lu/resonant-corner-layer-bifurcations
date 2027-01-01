module
public import Resonant.FibreGradient.Root

@[expose] public noncomputable section
namespace Corner.FibreScale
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
open FibreGradient (gradient3)
variable {r : ι → ℝ} {p₀ : ι → X B}


lemma diagonal (R : Regime ι) (P : ι → ℝ → Prop)
    (he : ∀ K : ℝ, ∀ᶠ i in R.l, P i (R.h i ^ K)) :
    ∃ r : ι → ℝ, (∀ᶠ i in R.l, 0 < r i) ∧ Cost R true r ∧ ∀ᶠ i in R.l, P i (r i) := by
  let Q (i : ι) (n : ℕ) := 0 < R.h i ∧ n * R.h i < 1 ∧ P i (R.h i ^ (n:ℝ))
  have hq (n : ℕ) : ∀ᶠ i in R.l, Q i n := by
    have hn := R.zero.const_mul (n:ℝ)
    rw [mul_zero] at hn
    exact R.pos.and ((hn.eventually (gt_mem_nhds one_pos)).and (he n))
  have hh : ∀ᶠ i in R.l, ∃ n : ℕ, ∃ _ : Unit, Q i n ∧ ∀ j, Q i j → j ≤ n := by
    filter_upwards [hq 0] with i hi
    obtain ⟨m,hm⟩ := exists_nat_gt (1/R.h i)
    have ht : {n | Q i n}.Finite := by
      refine (finite_Iio m).subset fun n hn => ?_
      have h' := (lt_div_iff₀ hi.1).mpr (show (n:ℝ)*R.h i < 1 from hn.2.1)
      exact_mod_cast h'.trans hm
    obtain ⟨n,hn,he⟩ := ht.exists_maximal ⟨0,hi⟩
    exact ⟨n,(),hn,fun j hj => le_of_not_gt fun hg => hg.not_ge (he hj hg.le)⟩
  obtain ⟨n,_,hn⟩ := ReverseTransfer.select₂ hh
  refine ⟨fun i => R.h i ^ (n i:ℝ),R.pos.mono fun _ hi => Real.rpow_pos_of_pos hi _,
    ?_,hn.mono fun _ hi => hi.1.2.2⟩
  intro K
  obtain ⟨m,hm⟩ := exists_nat_gt K
  filter_upwards [R.scale,hq m,hn] with i hi h₁ h₂
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hi.1 _)]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2
    (hm.le.trans (Nat.cast_le.mpr (h₂.2 _ h₁)))

lemma divided {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ι → Y}
    (h : Cost R true f) (K : ℝ) :
    Cost R true (fun i => (R.h i ^ K)⁻¹ • f i) :=
  (h.smul (Cost.power R (-K))).congr (R.pos.mono fun _ hi => by simp [Real.rpow_neg hi.le])

lemma dominated {Y : Type} [NormedAddCommGroup Y] {f : ι → Y}
    (h : Cost R true r) (he : ∀ᶠ i in R.l, ‖f i‖ ≤ r i) : Cost R true f :=
  Cost.of_le h (he.mono fun _ hi => hi.trans (Real.le_norm_self _))

end Corner.FibreScale
