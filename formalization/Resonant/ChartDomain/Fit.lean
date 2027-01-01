module
public import Resonant.ChartDomain.Width

@[expose] public noncomputable section
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}


def compress (M : Cylinder) (h : ℝ) (p : Slot) : Slot :=
  (p.1 / (h * M.a p.2.1), p.2)

lemma expand_compact (hd : Strip.Valid M h) (p : Slot) :
    CylinderOp.scalePoint M h (compress M h p) = p := by
  have ha := hd.pos p.2.1
  have hh := hd.hp
  simp [CylinderOp.scalePoint,CylinderOp.pairOf,Strip.radius,compress,
    mul_div_cancel₀ _ (mul_pos hh ha).ne']

lemma compact_expand (hd : Strip.Valid M h) (p : Slot) :
    compress M h (CylinderOp.scalePoint M h p) = p := by
  have ha := hd.pos p.2.1
  have hh := hd.hp
  simp [CylinderOp.scalePoint,CylinderOp.pairOf,Strip.radius,compress,
    mul_div_cancel_left₀ _ (mul_pos hh ha).ne']

lemma minscale (A : Assembly ν δ Γ U P₀ 𝓜 β) : ∃ a > 0, ∀ j x, 4*a < (𝓜 j).a x := by
  have aux (j) : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x, 4*a < (𝓜 j).a x := by
    have H := (A.sector j).frame
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Meridian.positive.le)
      H.sm.continuous.continuousOn
    have he : Tendsto (fun a : ℝ => 4*a) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const.mul continuous_id).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) (f := fun t : ℝ => 4*t)).tendsto
    filter_upwards [he.eventually (gt_mem_nhds (H.pos x))] with a ha y
    obtain ⟨z,hz,hy⟩ := H.per.exists_mem_Ico₀ Meridian.positive y
    rw [hy]
    exact lt_of_lt_of_le ha (hx (Ico_subset_Icc_self hz))
  exact ((eventually_mem_nhdsWithin.and (eventually_all.mpr aux))).exists

structure Fit (δ : Data N) (Y : ℝ → ℝ → E N) (M : Cylinder) (β : Field N)
    (ε h : ℝ) : Prop extends Width δ Y M β ε where
  valid : Strip.Valid M h
  inner : ∀ p : Slot, |p.1| ≤ 2 * Rlog h → |(CylinderOp.scalePoint M h p).1| < ε

lemma Width.fit (H : Width δ Y M β ε) : ∀ᶠ h in 𝓝[>] (0:ℝ), Fit δ Y M β ε h := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Meridian.positive.le)
    H.frame.sm.continuous.continuousOn
  have he : Tendsto (fun h => h * (2*Rlog h) * M.a x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using Strip.shrink.mul_const (M.a x)
  filter_upwards [Strip.valid H.model, he.eventually (gt_mem_nhds H.pos)] with h hd ht
  refine ⟨H,hd,fun p hp => ?_⟩
  obtain ⟨z,hz,he⟩ := H.frame.per.exists_mem_Ico₀ Meridian.positive p.2.1
  change |h * M.a p.2.1 * p.1| < ε
  rw [abs_mul,abs_of_pos (mul_pos hd.hp (hd.pos _)),mul_right_comm,he]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hp hd.hp.le)
    (hx (Ico_subset_Icc_self hz)) (hd.pos z).le (mul_nonneg hd.hp.le
      ((abs_nonneg _).trans hp))) ht

lemma Fit.weight (H : Fit δ Y M β ε h) (hp : |p.1| ≤ 2 * Rlog h) :
    β (place M (tube δ Y) h p) = Strip.valB M h (CylinderOp.pairOf p) :=
  H.weights _ (H.inner p hp).le

lemma Fit.location (H : Fit δ Y M β ε h) (hp : |p.1| ≤ 2 * Rlog h) :
    place M (tube δ Y) h p ∈ δ.Ω := H.interior (H.inner p hp).le


end Corner.ChartDomain
