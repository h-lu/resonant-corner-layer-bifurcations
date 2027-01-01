module
public import Resonant.ModePrimitive.Norm

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

def variation (S : Scale) (M : Cylinder) (h : ℝ) (k : ℕ) : Op S :=
  ∑ i, ∑ j, entry S (SlowEnergy.delta k (Strip.correction S M h i j)) i j

def loss (M : Cylinder) (h : ℝ) := price M * SlowEnergy.root h^9

lemma loss_nn (M : Cylinder) (hh : 0 < h) : 0 ≤ loss M h :=
  mul_nonneg (price_nn _) (pow_nonneg (SlowEnergy.root_pos hh).le _)

lemma original (S : Scale) (M : Cylinder) (h : ℝ) : variation S M h 0 = Strip.patch S M h := rfl

lemma realize (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (S : Scale) (k : ℕ) :
    SlowEnergy.change S M h k f g =
    ⟪Meridian.lift S hf,variation S M h k (Meridian.lift S hg)⟫_ℂ / (period:ℂ) := by
  simp only [SlowEnergy.change,variation,sum_apply,inner_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hF := SlowEnergy.slab (hd.corrected S i j) k
  rw [entry_pair,Words.cell,Words.part,Words.part,
    (slot_rep (lifted S hf) i).bracket_eq (hF.good.rep (slot_rep (lifted S hg) j))]

lemma bound (hm : ModelSmooth M) (hd : Strip.Valid M h) (ht : Thin S M h n)
    (hk : k ≤ n) (u w : graph S.A) :
    ‖⟪u,variation S M h k w⟫_ℂ‖ ≤ loss M h * normE M h w * normE M h u := by
  have he (i j : Axis) :=
    GroundForm.general hm hd.hp.le (pow_nonneg (SlowEnergy.root_pos hd.hp).le 9) le_rfl
      (SlowEnergy.slab (hd.corrected S i j) k).good (ht k hk i j) u w
  simp only [variation,sum_apply,inner_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => he i j)))).trans
  simp only [Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    loss,price,normE]
  norm_num
  exact le_of_eq (by ring)

lemma shift_cancel (hd : Strip.Valid M h) (he : rapidWave e)
    (hz : dx e = shift z • e) (H : Primitive S I z f g) (k : ℕ) :
    ⟪Meridian.lift S he,variation S M h k (Meridian.lift S H.rapid)⟫_ℂ =
      -⟪Meridian.lift S he,variation S M h (k+1) (Meridian.lift S H.smooth)⟫_ℂ := by
  have ht := SlowEnergy.derivative hd he H.smooth S k
  rw [hz,H.dx_eq,realize hd (smul_rapid he _) H.smooth,
    realize hd he (add_rapid H.rapid (smul_rapid H.smooth _)),realize hd he H.smooth,
    smul S he,add S H.rapid (smul_rapid H.smooth _),smul S H.smooth,
    inner_scale_left,conjugate,map_add,map_smul,inner_add_right,inner_scale_right] at ht
  apply (div_left_inj₀ period_ne).mp
  linear_combination ht

end Corner.ModePrimitive
