FROM python:3.12-slim
ARG MODEL=granite-107m
ENV CAIRN_EMBED_MODEL=$MODEL HF_HOME=/models HF_HUB_DISABLE_TELEMETRY=1 PYTHONDONTWRITEBYTECODE=1
RUN pip install --no-cache-dir "onnxruntime==1.32.0" "tokenizers==0.23.3" "numpy>=2" huggingface_hub starlette "uvicorn>=0.30" && useradd -r -u 10001 cairn
WORKDIR /app
COPY --chmod=0644 app.py .
# the pinned model revision is part of the image; the running service never goes online
RUN python -c "import app; print(app.Model('$MODEL').config_id)" && chmod -R a+rX /models
ENV HF_HUB_OFFLINE=1
USER cairn
EXPOSE 8791
CMD ["python", "app.py"]
