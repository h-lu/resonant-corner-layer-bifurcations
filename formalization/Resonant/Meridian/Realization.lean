module
public import Resonant.Meridian.Mass

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


structure Represents (u : graph A) (U : WaveJet) : Prop where
  val : Rep (J A u) U.val
  z : Rep (Z A u) U.z
  x : Rep (X A u) U.x

def jet (u : graph A) : WaveJet := ⟨view (J A u),view (Z A u),view (X A u)⟩

lemma realizes (u : graph A) : Represents u (jet u) :=
  ⟨Rep.view _,Rep.view _,Rep.view _⟩

lemma Represents.zero (A : Weight) : Represents (0 : graph A) zeroJet := by
  constructor <;> rw [map_zero] <;> exact Rep.zero

lemma Represents.weight (h : Represents u₀ U) : Rep (B A u₀) (times A U.val) :=
  (link_graph u₀).rep h.val

lemma Represents.same (h : Represents u₀ U) (k : Represents u₀ V) : U.same V :=
  ⟨h.val.unique k.val,h.z.unique k.z,h.x.unique k.x⟩

lemma weak_iff (hf : rapidWave f) (hg : rapidWave g) (hu : Rep y u) (hw : Rep y' w) :
    ⟪rep g,y⟫_ℂ + ⟪rep f,y'⟫_ℂ = 0 ↔ bracket g u + bracket f w = 0 := by
  rw [(read (mem hg)).scalar hu,(read (mem hf)).scalar hw,← mul_add,mul_eq_zero]
  exact or_iff_right period_ne

lemma Represents.domain (S : Scale) {u : graph S.A} (h : Represents u U) : WaveDomain U := by
  refine ⟨h.val.mem,h.z.mem,h.x.mem,from_weight S h.val.mem h.weight.mem,fun f hf => ?_⟩
  exact ⟨(weak_iff hf (dz_rapid hf) h.val h.z).mp (weak_graph u hf).1,
    (weak_iff hf (dx_rapid hf) h.val h.x).mp (weak_graph u hf).2⟩

def pack (U : WaveJet) (A : Weight) : Quad :=
  WithLp.toLp 2 ![rep U.val,rep U.z,rep U.x,rep (times A U.val)]

lemma pack_mem (S : Scale) (h : WaveDomain U) : pack U S.A ∈ graph S.A := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨link (read h₀) (read (weight_mem S h₀ h₃)),fun f hf => ?_⟩
  exact ⟨(weak_iff hf (dz_rapid hf) (read h₀) (read h₁)).mpr (h₄ f hf).1,
    (weak_iff hf (dx_rapid hf) (read h₀) (read h₂)).mpr (h₄ f hf).2⟩

def realize (S : Scale) (h : WaveDomain U) : graph S.A := ⟨_,pack_mem S h⟩

lemma represent (S : Scale) (h : WaveDomain U) : Represents (realize S h) U :=
  ⟨read h.1,read h.2.1,read h.2.2.1⟩

def lift (S : Scale) (h : rapidWave f) := realize S (domain h)

lemma lifted (S : Scale) (h : rapidWave f) : Represents (lift S h) (waveJet f) :=
  represent S (domain h)

lemma J_lift (S : Scale) (h : rapidWave f) : J S.A (lift S h) = rep f := rfl



lemma lower_jet (h : Represents v₀ U) (k : Represents v₁ V) :
    period * jetDistSq U V ≤ ‖v₀ - v₁‖^2 := by
  have hw : Rep (B S.A (v₀-v₁)) (times S.A (U.val - V.val)) :=
    (link_graph _).rep (by rw [map_sub]; exact h.val.sub k.val)
  rw [graph_norm,map_sub,map_sub,map_sub,(h.z.sub k.z).norm_sq,(h.x.sub k.x).norm_sq]
  have hh := lower_mass S (h.val.sub k.val) hw
  unfold jetDistSq
  linarith only [hh]

lemma upper_jet (S : Scale) : ∃ C ≥ (1:ℝ), ∀ {v₀ v₁ : graph S.A} {U V},
    Represents v₀ U → Represents v₁ V → ‖v₀-v₁‖^2 ≤ C*period * jetDistSq U V := by
  obtain ⟨C,hC,ha⟩ := upper_mass S
  refine ⟨C,hC,fun {v₀ v₁ U V} h k => ?_⟩
  have hw : Rep (B S.A (v₀-v₁)) (times S.A (U.val - V.val)) :=
    (link_graph _).rep (by rw [map_sub]; exact h.val.sub k.val)
  rw [graph_norm,map_sub,map_sub,map_sub,(h.z.sub k.z).norm_sq,(h.x.sub k.x).norm_sq]
  have hh := ha (h.val.sub k.val) hw
  have h₁ := mul_le_mul_of_nonneg_right hC
    (mul_nonneg positive.le (sq_nonneg (waveNorm (U.z-V.z))))
  have h₂ := mul_le_mul_of_nonneg_right hC
    (mul_nonneg positive.le (sq_nonneg (waveNorm (U.x-V.x))))
  unfold jetDistSq
  linarith only [hh,h₁,h₂]


end Corner.Meridian
