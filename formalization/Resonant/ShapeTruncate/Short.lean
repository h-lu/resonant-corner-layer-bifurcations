module
public import Resonant.ShapeTruncate.Uniform

@[expose] public noncomputable section
namespace Corner.ShapeTruncate
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeRemainder (Params base region)
open ShapeOrbit (tilt poly delay)
open ShapeTransport (coeff)
variable {k o J : ℕ} {p : Params} {y : Plane}

def difference (B : Block v P) (U : ShapeAmp.Terms) (J : ℕ)
    (ρ h : ℝ) (n m : ℕ) (y : Plane) : Wave :=
  demodulate n (ShapeFrame.waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m) -
    poly U J (ρ,momentum ρ h n) (step ρ n) y

lemma decompose (B : Block v P) (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) {o : ℕ} (he : ShapeSelect.length o = J+m) (a : ι) :
    difference B U J (d a) (R.h a) (N a) (M a) =
    ShapeRemainder.error B U d R N M (o,a) +
      (step (d a) (N a):ℂ)^J • tail U J m (base (d a) (R.h a) (N a)) := by
  let p := base (d a) (R.h a) (N a)
  change ShapeRemainder.actual B d R N M a - poly U J p.1 p.2 =
    (ShapeRemainder.actual B d R N M a - poly U (ShapeSelect.length o) p.1 p.2) +
      (p.2:ℂ)^J • tail U J m p
  rw [he,poly_split]
  abel

lemma bound (hh : 0 < h) (hk : 0 < momentum ρ h n) (hu : momentum ρ h n ≤ D)
    (b : ℝ) (J : ℕ) :
    h^J + ‖(step ρ n:ℂ)^J‖*b ≤ (D^J+b)*(step ρ n)^J := by
  have hs : 0 < step ρ n := by rw [step_eq hh.ne']; exact div_pos hh hk
  have he : h = momentum ρ h n * step ρ n := by
    rw [step_eq hh.ne',mul_div_cancel₀ _ hk.ne']
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.le,add_mul,mul_comm b,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ hh.le
    (he.trans_le (mul_le_mul_of_nonneg_right hu hs.le)) J) le_rfl

theorem short (Z₀ : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E)
    (i j k l J : ℕ) :
    ∃ b > 0, ∀ᶠ a in R.l, Estimate (difference B U J (d a) (R.h a) (N a) (M a))
      i j k l (b*(step (d a) (N a))^J) := by
  obtain ⟨o,ho,ho'⟩ := ((long Z₀ hk hi H hZ ha i j k l J).and
    (eventually_ge_atTop J)).exists
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show J ≤ ShapeSelect.length o by
    unfold ShapeSelect.length; omega)
  obtain ⟨b,hb,ht⟩ := uniform H ha.amp i j k l J m
  have hz := Z₀.zone (hi.trans interior_subset) H.ground.pos
  refine ⟨(ceiling v γ)^J+b,add_pos_of_nonneg_of_pos
    (pow_nonneg (Real.sqrt_nonneg _) _) hb,?_⟩
  filter_upwards [ho,R.pos,hz.k_pos H,hz.k_le,ShapeRemainder.base_in H hz]
    with a hr hh hp hu ha
  rw [decompose B U d R N M hm]
  exact (hr.add ((ht _ ha).smul _)).mono (bound hh hp hu b J)

end Corner.ShapeTruncate
